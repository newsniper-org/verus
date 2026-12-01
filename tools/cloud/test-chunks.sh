#!/bin/bash
# tools/cloud/test-chunks.sh list | <chunk> | new
#
# Runs one chunk of the rust_verify_test suite (chunks.txt), so that each run (compiling its test
# binaries and running them) stays well under a cloud session's 30-minute limit for a background
# command. `new` runs the test files that are in no chunk. Run the chunks one after another, never
# two at once in the same checkout (their test inputs collide).
#
# Z3 and cvc5: VERUS_Z3_PATH / VERUS_CVC5_PATH, or source/z3 and source/cvc5.
# Threads: VERUS_TEST_THREADS (default 2).
set -o pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
chunks="$here/chunks.txt"
case "${1:-}" in
    "") echo "usage: $0 list | <chunk> | new" >&2; exit 2 ;;
    list) grep -v '^#' "$chunks" | cut -d: -f1; echo new; exit 0 ;;
esac
cd "$root/source" || exit 1
all=$(ls rust_verify_test/tests/*.rs | xargs -n1 basename | sed 's/\.rs$//')
listed=" $(grep -v '^#' "$chunks" | cut -d: -f2- | tr '\n' ' ') "
if [ "$1" = new ]; then
    files=$(for f in $all; do case "$listed" in *" $f "*) ;; *) echo "$f" ;; esac; done)
else
    files=$(grep "^$1:" "$chunks" | cut -d: -f2-)
    [ -n "$files" ] || { echo "no chunk named $1" >&2; exit 2; }
fi
[ -n "$files" ] || { echo "no test files"; exit 0; }
source ../tools/activate > /dev/null 2>&1 || exit 1
args=()
for f in $files; do args+=(--test "$f"); done
log=$(mktemp -t "verus-tests-$1-XXXX.log")
vargo test --release -p rust_verify_test "${args[@]}" --no-fail-fast -- \
    --test-threads="${VERUS_TEST_THREADS:-2}" > "$log" 2>&1
status=$?
grep -E '^test result' "$log" | awk '{p+=$4; f+=$6; i+=$8} END {print "passed", p, "failed", f, "ignored", i}'
grep -E ' FAILED$' "$log" | head -40
echo "chunk $1: exit $status, log $log"
exit $status
