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
    $log = Get-Content -LiteralPath CoreChecks.log -Encoding UTF8
    if ($log[-1] -notlike 'PASS - 158*' -or $log[1] -notlike 'Fresh project output: *') {throw 'Missing core check'}
    $obj = (Resolve-Path -LiteralPath $log[1].Substring(22)).Path
    if ((Split-Path $obj) -ne (Resolve-Path .lake).Path -or (Split-Path $obj -Leaf) -notmatch '^audit-[0-9a-f]{32}$') {throw 'Unexpected project directory'}
    $checked = 0
    foreach ($line in $log) {
        if ($line -cmatch '^([A-F0-9]{64})  ([A-Za-z0-9.-]+)$') {
            if ((Get-FileHash -LiteralPath $Matches[2] -Algorithm SHA256).Hash -ne $Matches[1]) { throw "Stale core input: $line" }
            $checked++
        }
    }
    if ($checked -ne 23) {throw 'Wrong core manifest'}
    $second = Get-Content -LiteralPath AnalysisChecks.log -Encoding UTF8
    if ($second[-1] -notlike 'PASS - 78*' -or $second[1] -ne "Core and analysis output: $obj") {throw 'Missing analysis check'}
    $count = 0
    foreach ($line in $second) {
        if ($line -cmatch '^([A-F0-9]{64})  ([A-Za-z0-9.-]+)$') {
            if ((Get-FileHash -LiteralPath $Matches[2] -Algorithm SHA256).Hash -ne $Matches[1]) {throw "Stale source: $line"}
            $count++
        }
    }
    if ($count -ne 15) {throw 'Wrong analysis manifest'}
    $third = Get-Content -LiteralPath StackChecks.log -Encoding UTF8
    if ($third[-1] -notlike 'PASS - 16*' -or $third[1] -ne "Core and analysis output: $obj") {throw 'Missing stack check'}
    $count = 0
    foreach ($line in $third) {
        if ($line -cmatch '^([A-F0-9]{64})  ([A-Za-z0-9.-]+)$') {
            if ((Get-FileHash -LiteralPath $Matches[2] -Algorithm SHA256).Hash -ne $Matches[1]) {throw "Stale source: $line"}
            $count++
        }
    }
    if ($count -ne 7) {throw 'Wrong stack manifest'}
    $fourth = Get-Content -LiteralPath TypeChecks.log -Encoding UTF8
    if ($fourth[-1] -notlike 'PASS - 55*' -or $fourth[1] -ne "Core and analysis output: $obj") {throw 'Missing type check'}
    $count = 0
    foreach ($line in $fourth) {
        if ($line -cmatch '^([A-F0-9]{64})  ([A-Za-z0-9.-]+)$') {
            if ((Get-FileHash -LiteralPath $Matches[2] -Algorithm SHA256).Hash -ne $Matches[1]) {throw "Stale source: $line"}
            $count++
        }
    }
    if ($count -ne 13) {throw 'Wrong type manifest'}
    $fifth = Get-Content -LiteralPath PreflatChecks.log -Encoding UTF8
    if ($fifth[-1] -notlike 'PASS - 20*' -or $fifth[1] -ne "Core and analysis output: $obj") {throw 'Missing Preflat check'}
    $count = 0
    foreach ($line in $fifth) {
        if ($line -cmatch '^([A-F0-9]{64})  ([A-Za-z0-9.-]+)$') {
            if ((Get-FileHash -LiteralPath $Matches[2] -Algorithm SHA256).Hash -ne $Matches[1]) {throw "Stale source: $line"}
            $count++
        }
    }
    if ($count -ne 8) {throw 'Wrong Preflat manifest'}
    $sixth = Get-Content -LiteralPath ExtensionsChecks.log -Encoding UTF8
    if ($sixth[-1] -notlike 'PASS - 66*' -or $sixth[1] -ne "Core and analysis output: $obj") {throw 'Missing Extensions check'}
    $count = 0
    foreach ($line in $sixth) {
        if ($line -cmatch '^([A-F0-9]{64})  ([A-Za-z0-9.-]+)$') {
            if ((Get-FileHash -LiteralPath $Matches[2] -Algorithm SHA256).Hash -ne $Matches[1]) {throw "Stale source: $line"}
            $count++
        }
    }
    if ($count -ne 16) {throw 'Wrong Extensions manifest'}
    $seventh = Get-Content -LiteralPath SitesChecks.log -Encoding UTF8
    if ($seventh[-1] -notlike 'PASS - 21*' -or $seventh[1] -ne "Core and analysis output: $obj") {throw 'Missing Sites check'}
    $count = 0
    foreach ($line in $seventh) {
        if ($line -cmatch '^([A-F0-9]{64})  ([A-Za-z0-9.-]+)$') {
            if ((Get-FileHash -LiteralPath $Matches[2] -Algorithm SHA256).Hash -ne $Matches[1]) {throw "Stale source: $line"}
            $count++
        }
    }
    if ($count -ne 7) {throw 'Wrong Sites manifest'}
    $eighth = Get-Content -LiteralPath MotionChecks.log -Encoding UTF8
    if ($eighth[-1] -notlike 'PASS - 45*' -or $eighth[1] -ne "Core and analysis output: $obj") {throw 'Missing Motion check'}
    $count = 0
    foreach ($line in $eighth) {
        if ($line -cmatch '^([A-F0-9]{64})  ([A-Za-z0-9.-]+)$') {
            if ((Get-FileHash -LiteralPath $Matches[2] -Algorithm SHA256).Hash -ne $Matches[1]) {throw "Stale source: $line"}
            $count++
        }
    }
    if ($count -ne 11) {throw 'Wrong Motion manifest'}
    $lib = "$ml/.lake/build/lib/lean"
    if (-not (Test-Path "$lib/Mathlib/Analysis/Subadditive.olean")) {
        $lib = (Resolve-Path -LiteralPath '.lake/ext/.lake/build/lib/lean').Path
    }
    if (-not (Test-Path "$lib/Mathlib/Analysis/SpecialFunctions/Log/Basic.olean")) {throw 'Missing analysis cache'}
    $env:LEAN_PATH = (@($obj,$lib) +
        @(Get-ChildItem "$ml/.lake/packages" -Directory | ForEach-Object { "$($_.FullName)/.lake/build/lib/lean" })) -join [IO.Path]::PathSeparator
    $version = & lean --version
    if ($LASTEXITCODE -ne 0 -or "$version" -notmatch '4\.24\.0,.*797c613eb9b6d4ec95db23e3e00af9ac6657f24b') {
        throw "Unexpected Lean: $version"
    }
    $version
    "Core and analysis output: $obj"
    $modules = 'SplitBounds','Weights','MixStep','ShiftPath','Translation','PaperExample'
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
    $targets = @(Get-Content AuditJoint.lean -Encoding UTF8 | ForEach-Object {
        if ($_ -cmatch '^#print axioms (\S+)$') { $Matches[1] }
    })
    if ($names.Count -ne 30 -or $targets.Count -ne 30 -or
        (Compare-Object -CaseSensitive $names $targets)) { throw 'Review theorem inventory' }
    $audit = & lean -DwarningAsError=true AuditJoint.lean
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
    foreach ($f in @('lean-toolchain','VerifyJoint.ps1','AuditJoint.lean') + @($modules | ForEach-Object { "$_.lean" })) {
        "$( (Get-FileHash $f -Algorithm SHA256).Hash )  $f"
    }
    "PASS - $($names.Count) named lemmas and theorems audited. AT14.etoBinary and AT14.siteBinary with internal midpoint proof."
} finally {
    $env:LEAN_PATH = $oldLean
    $env:PATH = $oldPath
    [Console]::OutputEncoding = $oldEncoding
    Pop-Location
}
