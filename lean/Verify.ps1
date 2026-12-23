param([string]$MathlibRoot = (Join-Path $PSScriptRoot '../Dependencies/mathlib4-4.24.0'))
$ErrorActionPreference = 'Stop'
$oldPath = $env:PATH
$oldLean = $env:LEAN_PATH
$oldEncoding = [Console]::OutputEncoding
$ml = (Resolve-Path -LiteralPath $MathlibRoot).Path
Push-Location -LiteralPath $PSScriptRoot
try {
    [Console]::OutputEncoding = [Text.Encoding]::UTF8
    $env:PATH = (Join-Path $HOME '.elan/bin') + [IO.Path]::PathSeparator + $oldPath
    $pin = (Get-Content lean-toolchain -Raw).Trim()
    if ($pin -ne 'leanprover/lean4:v4.24.0' -or (Get-Content "$ml/lean-toolchain" -Raw).Trim() -ne $pin) {
        throw 'Toolchain pin mismatch'
    }
    if ((Get-FileHash "$ml/lake-manifest.json" -Algorithm SHA256).Hash -ne
        'D1208145605D20579ECC91977126E7647E0216A3F7B7D2B9A55D33D040BCD0B8') {
        throw 'Mathlib dependency manifest mismatch'
    }
    $obj = (New-Item -Type Directory -Path (Join-Path .lake ('audit-'+[Guid]::NewGuid().ToString('N')))).FullName
    $env:LEAN_PATH = (@($obj,"$ml/.lake/build/lib/lean") +
        @(Get-ChildItem "$ml/.lake/packages" -Directory | ForEach-Object { "$($_.FullName)/.lake/build/lib/lean" })) -join [IO.Path]::PathSeparator
    $version = & lean --version
    if ($LASTEXITCODE -ne 0 -or "$version" -notmatch '4\.24\.0,.*797c613eb9b6d4ec95db23e3e00af9ac6657f24b') {
        throw "Unexpected Lean: $version"
    }
    $version
    "Fresh project output: $obj"
    $modules = 'Blocks','Local','Dyadic','Orbit','Symmetry','Window','Comparison',
        'Horner','Arrays','Broadcast','Copies','Wires','Leading','Tags','CopyMap','CopyProof','Packing','Detour','WireFormula','Triangle'
    $names = @()
    foreach ($m in $modules) {
        $src = "$m.lean"
        foreach ($line in Get-Content $src -Encoding UTF8) {
            if ($line -cmatch '\b(sorry|admit|sorryAx|axiom|native_decide|unsafe)\b') {
                throw "Review forbidden marker in $src -- $line"
            }
            if ($line -cmatch '^(?:@\[simp\] )?(?:theorem|lemma) ([A-Za-z0-9_]+)') {
                $names += "AT14.$($Matches[1])"
            }
        }
        & lean -DwarningAsError=true -o "$obj/$m.olean" $src
        if ($LASTEXITCODE -ne 0) { throw "Compilation failed: $src" }
        "Built $src"
    }
    $targets = @(Get-Content Audit.lean -Encoding UTF8 | ForEach-Object {
        if ($_ -cmatch '^#print axioms (\S+)$') { $Matches[1] }
    })
    if ($names.Count -ne 158 -or $targets.Count -ne 158 -or
        (Compare-Object -CaseSensitive $names $targets)) { throw 'Review theorem inventory' }
    $audit = & lean -DwarningAsError=true Audit.lean
    $audit
    if ($LASTEXITCODE -ne 0) { throw 'Audit failed' }
    $joined = $audit -join ' '
    foreach ($name in $names) {
        if ($joined -cnotmatch ("'"+[regex]::Escape($name)+"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")) {
            throw "Missing audit: $name"
        }
        $deps = $Matches[1]
        if ($deps) {
            foreach ($a in $deps.Split(',')) {
                if ($a.Trim() -cnotin 'propext','Classical.choice','Quot.sound') { throw "$name uses $a" }
            }
        }
    }
    foreach ($f in @('lean-toolchain','Verify.ps1','Audit.lean') + @($modules | ForEach-Object { "$_.lean" })) {
        "$( (Get-FileHash $f -Algorithm SHA256).Hash )  $f"
    }
    "PASS - $($names.Count) named lemmas and theorems audited. Partial AT14 only. binaryStrip assumes StripLaws; metricCopy assumes Calibration."
} finally {
    $env:LEAN_PATH = $oldLean
    $env:PATH = $oldPath
    [Console]::OutputEncoding = $oldEncoding
    Pop-Location
}
