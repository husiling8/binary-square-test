#requires -Version 7.0
# Read-only preflight, followed by the unmodified nine-stage verifier.
[CmdletBinding()]
param(
    [string]$MathlibRoot = (Join-Path $PSScriptRoot 'Dependencies/mathlib4-4.24.0'),
    [switch]$CheckOnly
)
$ErrorActionPreference = 'Stop'
$src = Join-Path $PSScriptRoot 'lean'
if (-not (Test-Path -LiteralPath $MathlibRoot -PathType Container)) {
    throw "Mathlib directory not found. See docs/REPRODUCE.md or set -MathlibRoot."
}
$ml = (Resolve-Path -LiteralPath $MathlibRoot).Path
$pin = 'leanprover/lean4:v4.24.0'
$revision = 'f897ebcf72cd16f89ab4577d0c826cd14afaafc7'
$lock = 'D1208145605D20579ECC91977126E7647E0216A3F7B7D2B9A55D33D040BCD0B8'
foreach ($root in @($src, $ml)) {
    if ((Get-Content -LiteralPath "$root/lean-toolchain" -Raw).Trim() -cne $pin) {
        throw "Expected $pin in $root/lean-toolchain"
    }
}
if ((Get-FileHash -LiteralPath "$ml/lake-manifest.json" -Algorithm SHA256).Hash -ne $lock) {
    throw 'Unexpected Mathlib manifest. Use the pinned checkout with LF line endings.'
}
if (Test-Path -LiteralPath "$ml/.git") {
    $head = & git -C $ml rev-parse HEAD
    if ($LASTEXITCODE -ne 0 -or $head -cne $revision) { throw "Expected Mathlib commit $revision" }
    'Mathlib Git revision matches.'
} else {
    Write-Warning 'No Mathlib Git metadata. The manifest was checked, the Git revision was not.'
}
$imports = @(Get-ChildItem -LiteralPath $src -File -Filter '*.lean' |
    Select-String -CaseSensitive -Pattern '^import (Mathlib\.[A-Za-z0-9_.]+)$' |
    ForEach-Object { $_.Matches[0].Groups[1].Value } |
    Sort-Object -CaseSensitive -Unique)
if ($imports.Count -ne 15) { throw 'Unexpected Mathlib direct import count. Check the source version.' }
$missing = @($imports | Where-Object {
    $path = Join-Path "$ml/.lake/build/lib/lean" ($_.Replace('.', '/') + '.olean')
    -not (Test-Path -LiteralPath $path -PathType Leaf)
})
if ($missing.Count) {
    throw "Missing direct imports ($($missing -join ', ')). Prepare the cache in this Mathlib directory as described in docs/REPRODUCE.md."
}
if (-not (Test-Path -LiteralPath "$ml/.lake/packages" -PathType Container)) {
    throw 'Missing Mathlib packages. See docs/REPRODUCE.md.'
}
'Preflight passed for the toolchain pins, manifest and 15 direct Mathlib imports.'
if ($CheckOnly) {
    'No Lean compilation was requested. Transitive dependencies were not checked.'
    return
}
& (Join-Path $src 'VerifyAll.ps1') -MathlibRoot $ml
