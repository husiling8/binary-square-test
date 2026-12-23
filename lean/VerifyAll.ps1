param(
    [string]$MathlibRoot = (Join-Path $PSScriptRoot '../Dependencies/mathlib4-4.24.0'),
    [switch]$ReviewOnly
)
$ErrorActionPreference = 'Stop'
$ml = (Resolve-Path -LiteralPath $MathlibRoot).Path
Push-Location -LiteralPath $PSScriptRoot
try {
    $stages = @(
        @('Verify.ps1',         'CoreChecks.log',     158),
        @('VerifyAnalysis.ps1', 'AnalysisChecks.log',  78),
        @('VerifyStack.ps1',    'StackChecks.log',     16),
        @('VerifyTypes.ps1',    'TypeChecks.log',      55),
        @('VerifyPreflat.ps1',  'PreflatChecks.log',   20),
        @('VerifyExtensions.ps1','ExtensionsChecks.log',66),
        @('VerifySites.ps1',    'SitesChecks.log',    21),
        @('VerifyMotion.ps1',   'MotionChecks.log',   45),
        @('VerifyJoint.ps1',    'JointChecks.log',    30)
    )
    $directory = $null
    $names = @()
    $modules = @()
    foreach ($stage in $stages) {
        $script, $file, $expected = $stage
        if (-not $ReviewOnly) {
            & (Join-Path $PSScriptRoot $script) -MathlibRoot $ml | Tee-Object -FilePath $file
        }
        $lines = Get-Content -LiteralPath $file -Encoding UTF8
        if ($lines[-1] -notlike "PASS - $expected *") {throw "Check failed: $file"}
        $path = $lines[1] -replace '^(Fresh project output|Core and analysis output): ', ''
        if ($null -eq $directory) { $directory = $path }
        if ($path -cne $directory) { throw 'Different output directories' }
        $proofs = 0
        foreach ($line in $lines) {
            if ($line -cmatch "^'(AT14\.[A-Za-z0-9_]+)' (does not depend on any axioms|depends on axioms:)") {
                $names += $Matches[1]
                $proofs++
            }
            if ($line -cmatch '^Built ([A-Za-z0-9_]+)\.lean$') { $modules += $Matches[1] }
            if ($line -cmatch '^([A-F0-9]{64})  ([A-Za-z0-9.-]+)$') {
                if ((Get-FileHash -LiteralPath $Matches[2] -Algorithm SHA256).Hash -ne $Matches[1]) {
                    throw "Source has changed since the audit: $line"
                }
            }
        }
        if ($proofs -ne $expected) {throw "Wrong count: $file"}
    }
    if ($names.Count -ne 489 -or ($names | Sort-Object -Unique -CaseSensitive).Count -ne 489) {throw 'Proof inventory mismatch'}
    $source = @(Get-ChildItem -File -Filter '*.lean' | Where-Object { $_.BaseName -notin 'Audit','AuditAnalysis','AuditStack','AuditTypes','AuditPreflat','AuditExtensions','AuditSites','AuditMotion','AuditJoint' } | ForEach-Object {$_.BaseName})
    if ($modules.Count -ne 82 -or (Compare-Object -CaseSensitive $source $modules)) {throw 'Source module mismatch'}
    if ($ReviewOnly) { 'Existing logs and source hashes checked. No compilation requested.' }
    else { 'Fresh project rebuild finished.' }
    'PASS - 82 modules, 489 audited names. AT14.squareTest under PreflatRules and ShiftLaw. AT14.etoBinary and AT14.siteBinary prove the coordinate conclusions with no external midpoint premise.'
} finally {
    Pop-Location
}
