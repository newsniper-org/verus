$z3_version = "5.4.2"
# (fork) 5.4.2 is not released yet: take it from Z3's nightly build (see get-z3.sh)
$z3_tag = "Nightly"
$filename = "z3-$z3_version-x64-win"

$download_url = "https://github.com/Z3Prover/z3/releases/download/$z3_tag/$filename.zip"
Invoke-WebRequest -Uri $download_url -OutFile "$filename.zip"
Expand-Archive -Path "$filename.zip" -DestinationPath "."
Copy-Item "$filename/bin/z3.exe" -Destination "."
Remove-Item -Recurse -Force "$filename"
Remove-Item "$filename.zip"
