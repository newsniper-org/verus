#!/bin/bash
# Setup script for a Claude Code cloud environment that works on this fork (branch fip-refactor).
# Paste it into the project's cloud environment (Environment > setup script). It runs as root on
# Ubuntu 24.04 before Claude Code starts, and must finish in about five minutes so that the
# environment's filesystem snapshot is cached for later sessions. It only fetches tools; Verus
# itself is built in the session (see CLAUDE.md).
#
# Environment variables to set in the environment (they are not set while this script runs):
#   VERUS_Z3_PATH=/opt/verus-tools/z3
#   VERUS_CVC5_PATH=/opt/verus-tools/cvc5
#   CARGO_BUILD_JOBS=4
# Network: "Limited" with package managers allowed, plus github.com,
# objects.githubusercontent.com and release-assets.githubusercontent.com (cvc5's release asset).
set -euo pipefail
TOOLS=/opt/verus-tools
mkdir -p "$TOOLS"

# 1. Rust 1.100.0 with rustc-dev and llvm-tools (what rust-toolchain.toml pins)
if ! command -v rustup > /dev/null 2>&1; then
    curl -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain none
fi
export PATH="$HOME/.cargo/bin:$PATH"
rustup toolchain install 1.100.0 --profile minimal \
    --component rustc,rust-std,cargo,rustfmt,rustc-dev,llvm-tools

# 2. cvc5 1.3.4 (static), for the tests and options that use cvc5
if [ ! -x "$TOOLS/cvc5" ]; then
    d=$(mktemp -d)
    curl -sSfL -o "$d/cvc5.zip" \
        https://github.com/cvc5/cvc5/releases/download/cvc5-1.3.4/cvc5-Linux-x86_64-static.zip
    python3 -m zipfile -e "$d/cvc5.zip" "$d"
    install -m 755 "$d/cvc5-Linux-x86_64-static/bin/cvc5" "$TOOLS/cvc5"
    rm -rf "$d"
fi

# 3. Z3 5.4.2. Z3's own nightly build needs glibc 2.43 and does not run on Ubuntu 24.04 (glibc
# 2.39), so the project files hold a static (musl) build of the same Z3 commit (433f6dc, the
# nightly that this branch was tested with), xz-compressed or not. Only a binary with one of these
# checksums is installed. If the project files are not mounted while this script runs, the session
# installs it (CLAUDE.md).
z3_sha256="e73a55b8d784daa3f70a7103e8d56479d2bcb832ab4e76e346d5f42be3a17671 z3-musl-snmalloc
3fdaa3968a1302e887f03b2b41df5ada5f65fece135cd338f40d04f2aca0427d z3-musl-rpmalloc
707b57fa474c09b79222ac159841f6155c42aef3567aadd3ec9bbc05725fec1d z3-musl-scudo
d35c4df48fb42391c8acc45b21bc25ddbdd560a6981c9f81b514947879a8f02a z3-musl-mallocng"
install_z3() {  # install_z3 <file in /mnt/project-files>
    local src="/mnt/project-files/$1" tmp
    [ -f "$src" ] || return 1
    tmp=$(mktemp)
    case "$src" in
        *.xz) python3 -c 'import lzma, shutil, sys; shutil.copyfileobj(lzma.open(sys.argv[1]), open(sys.argv[2], "wb"))' "$src" "$tmp" ;;
        *) cp "$src" "$tmp" ;;
    esac
    if ! echo "$z3_sha256" | grep -q "^$(sha256sum "$tmp" | cut -d' ' -f1) "; then
        echo "z3: $1 has an unknown checksum; not installed" >&2
        rm -f "$tmp"
        return 1
    fi
    install -m 755 "$tmp" "$TOOLS/z3"
    rm -f "$tmp"
}
for f in z3-musl-snmalloc.xz z3-musl-snmalloc z3-musl-rpmalloc.xz z3-musl-rpmalloc \
         z3-musl-scudo.xz z3-musl-scudo z3-musl-mallocng.xz z3-musl-mallocng; do
    install_z3 "$f" && break
done
if [ -x "$TOOLS/z3" ]; then "$TOOLS/z3" --version; else echo "z3: not installed by setup"; fi
"$TOOLS/cvc5" --version | head -1
