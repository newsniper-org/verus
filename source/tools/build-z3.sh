#! /bin/bash -eu

# (fork) Build Z3 from source at the commit whose nightly Verus was tested with
# (`z3_tested_build` in get-z3.sh), and put the binary at ./z3. Z3's nightly release is replaced
# every day, so CI cannot download the tested build; building it gives the same Z3 on every run.
# Needs git, cmake, ninja and a C++ compiler. The binary is linked statically against libz3.
# Z3_CMAKE_GENERATOR picks another CMake generator (CI's Windows job uses Visual Studio, which needs
# no developer shell); the binary is then ./z3.exe on Windows.
#
# usage: tools/build-z3.sh [work dir]   (default: ./z3-build)

z3_tested_build=$(sed -n 's/^z3_tested_build="\([0-9a-f]*\)"$/\1/p' "$(dirname "$0")/get-z3.sh")
if [ -z "$z3_tested_build" ]; then
    echo "error: no z3_tested_build in get-z3.sh" >&2
    exit 1
fi
work="${1:-z3-build}"

if [ ! -d "$work/src/.git" ]; then
    mkdir -p "$work"
    git init -q "$work/src"
    git -C "$work/src" remote add origin https://github.com/Z3Prover/z3.git
fi
git -C "$work/src" fetch -q --depth 1 origin "$z3_tested_build"
git -C "$work/src" checkout -q --force FETCH_HEAD

cmake -S "$work/src" -B "$work/out" -G "${Z3_CMAKE_GENERATOR:-Ninja}" \
    -DCMAKE_BUILD_TYPE=Release \
    -DZ3_BUILD_LIBZ3_SHARED=OFF \
    -DZ3_BUILD_TEST_EXECUTABLES=OFF \
    -DZ3_INCLUDE_GIT_HASH=ON \
    -DZ3_INCLUDE_GIT_DESCRIBE=OFF
cmake --build "$work/out" --target shell --config Release

exe=""
case "$(uname)" in MINGW*|MSYS*|CYGWIN*) exe=".exe" ;; esac
built=""
for f in "$work/out/z3$exe" "$work/out/Release/z3$exe"; do
    if [ -f "$f" ]; then built="$f"; break; fi
done
if [ -z "$built" ]; then
    echo "error: no z3$exe under $work/out" >&2
    exit 1
fi
rm -f "z3$exe"
cp "$built" "z3$exe"
"./z3$exe" --version
