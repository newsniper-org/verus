$z3_version = "5.4.2"
# (fork) 5.4.2 is not released yet: take it from Z3's nightly build (see get-z3.sh)
$z3_tag = "Nightly"
$z3_tested_build = "433f6dc34c1b92a9d3e4aa53fb5a7b9952788809"
$filename = "z3-$z3_version-x64-win"

$download_url = "https://github.com/Z3Prover/z3/releases/download/$z3_tag/$filename.zip"
Invoke-WebRequest -Uri $download_url -OutFile "$filename.zip"
Expand-Archive -Path "$filename.zip" -DestinationPath "."
Copy-Item "$filename/bin/z3.exe" -Destination "."
Remove-Item -Recurse -Force "$filename"
Remove-Item "$filename.zip"

# (fork) check that the binary runs, and, for the nightly, whether Verus was tested with this build
$z3_version_out = (& .\z3.exe --version | Out-String).Trim()
if ($LASTEXITCODE -ne 0) {
    Write-Error "the downloaded Z3 ($filename) does not run on this system"
    exit 1
}
Write-Output $z3_version_out
if ($z3_tag -eq "Nightly") {
    if ($z3_version_out -match 'build hashcode ([0-9a-f]+)') {
        $z3_build = $Matches[1]
        if ($z3_build -ne $z3_tested_build) {
            Write-Warning "this Z3 nightly was built from Z3 commit $z3_build; Verus was tested with the one built from $z3_tested_build"
        }
    } else {
        Write-Warning "this Z3 does not say which Z3 commit it was built from; Verus was tested with the nightly built from $z3_tested_build"
    }
}
