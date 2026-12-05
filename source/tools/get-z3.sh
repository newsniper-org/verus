#! /bin/bash -eu

z3_version="5.4.2"
# (fork) 5.4.2 was never released: Z3 went from the 5.4.2 nightly to 5.5.0 (2026-12-05), and the
# nightly now carries 5.5.x, so this download of 5.4.2 fails. Verus was tested with the nightly
# built from Z3 commit $z3_tested_build; tools/build-z3.sh builds that commit from source (CI does
# this on every platform).
z3_tag="Nightly"
z3_tested_build="433f6dc34c1b92a9d3e4aa53fb5a7b9952788809"

# The OS/libc suffix in each release artifact's name is specific to the Z3
# version (it tracks the platform Z3's CI built that release on), so these
# strings must be revisited on every Z3 upgrade -- they cannot be derived from
# $z3_version alone. See https://github.com/Z3Prover/z3/releases.
if [ `uname` == "Darwin" ]; then
    if [[ $(uname -m) == 'arm64' ]]; then
        filename="z3-$z3_version-arm64-osx-13.3"
    elif [[ $(uname -m) == 'x86_64' ]]; then
        filename="z3-$z3_version-x64-osx-13.3"
    else
        echo "Unsupported architecture $(uname -m)"
        exit -1
    fi
elif [ `uname` == "Linux" ]; then
    if [[ $(uname -m) == 'aarch64' ]]; then
        filename="z3-$z3_version-arm64-glibc-2.38"
    elif [[ $(uname -m) == 'x86_64' ]]; then
        # (fork) 5.4.1 used glibc-2.39 and the 5.4.2 nightly glibc-2.43; try both
        filename="z3-$z3_version-x64-glibc-2.39"
        alt_filename="z3-$z3_version-x64-glibc-2.43"
    else
        echo "Unsupported architecture $(uname -m)"
        exit -1
    fi
elif [[ $(uname) == "MINGW64_NT"* ]]; then
    # Git Bash runs emulated on Windows arm64, so `uname -m` says x86_64 there;
    # only the system name carries the -ARM64 suffix.
    if [[ $(uname) == *"-ARM64" ]]; then
        filename="z3-$z3_version-arm64-win"
    else
        filename="z3-$z3_version-x64-win"
    fi
fi

URL="https://github.com/Z3Prover/z3/releases/download/$z3_tag/$filename.zip"

echo "Downloading: $URL"
if ! curl -f -L -o "$filename.zip" "$URL" && [ -n "${alt_filename:-}" ]; then
    filename="$alt_filename"
    URL="https://github.com/Z3Prover/z3/releases/download/$z3_tag/$filename.zip"
    echo "Downloading: $URL"
    curl -f -L -o "$filename.zip" "$URL"
fi
unzip "$filename.zip"

# delete the existing z3 because of caching issue on macs
rm -f z3

cp "$filename/bin/z3" .
rm -r "$filename"
rm "$filename.zip"
echo "z3 located at $(pwd)"
# (fork) check that the binary runs here: the 5.4.2 nightly's Linux x64 build needs glibc 2.43
# (Ubuntu 24.04 has 2.39), and without this check the failure would only show up in vargo
if ! z3_version_out=$(./z3 --version); then
    rm -f z3
    echo "error: the downloaded Z3 ($filename) does not run on this system; Z3's $z3_version nightly for Linux x64 needs glibc 2.43 or newer" >&2
    exit 1
fi
echo "$z3_version_out"
if [ "$z3_tag" == "Nightly" ]; then
    # (fork) the nightly moves: say which build this is, and whether Verus was tested with it
    z3_build=$(echo "$z3_version_out" | sed -n 's/.*build hashcode \([0-9a-f]*\).*/\1/p')
    if [ -z "$z3_build" ]; then
        echo "warning: this Z3 does not say which Z3 commit it was built from; Verus was tested with the nightly built from $z3_tested_build"
    elif [ "$z3_build" != "$z3_tested_build" ]; then
        echo "warning: this Z3 nightly was built from Z3 commit $z3_build; Verus was tested with the one built from $z3_tested_build"
    fi
fi
