#! /bin/bash -eu

z3_version="5.4.2"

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

URL="https://github.com/Z3Prover/z3/releases/download/z3-$z3_version/$filename.zip"

echo "Downloading: $URL"
if ! curl -f -L -o "$filename.zip" "$URL" && [ -n "${alt_filename:-}" ]; then
    filename="$alt_filename"
    URL="https://github.com/Z3Prover/z3/releases/download/z3-$z3_version/$filename.zip"
    echo "Downloading: $URL"
    curl -f -L -o "$filename.zip" "$URL"
fi
unzip "$filename.zip"

# delete the existing z3 because of caching issue on macs
rm -f z3

cp "$filename/bin/z3" .
echo "z3 located at $(pwd)"
rm -r "$filename"
rm "$filename.zip"
