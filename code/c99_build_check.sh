#!/usr/bin/env bash
set -euo pipefail

# C99 build, FMA=0 disassembly check, -O0 == -O2 == UBSan+ASan parity, and paired sabotage controls.
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SRC="$SCRIPT_DIR/certify_robin_opial.c"
if [ $# -ge 1 ]; then
    if [ -z "$1" ]; then
        echo "FAIL: output directory argument must not be empty" >&2
        exit 1
    fi
    PARENT_DIR="$1"
else
    PARENT_DIR="$SCRIPT_DIR/.c99_build"
fi
mkdir -p "$PARENT_DIR"
WORK_DIR="$PARENT_DIR/run_$$"
mkdir "$WORK_DIR" || { echo "FAIL: exclusive run directory $WORK_DIR already exists" >&2; exit 1; }

cleanup() {
    rm -f "$WORK_DIR/cert_O0" "$WORK_DIR/cert_O2" "$WORK_DIR/cert_ubsan" \
          "$WORK_DIR/disasm_O2.txt" \
          "$WORK_DIR/out_O0.txt" "$WORK_DIR/out_O2.txt" "$WORK_DIR/out_ubsan.txt" \
          "$WORK_DIR/selftest_O0.txt" "$WORK_DIR/selftest_O2.txt" "$WORK_DIR/selftest_ubsan.txt"
    rmdir "$WORK_DIR" 2>/dev/null || true
}
trap cleanup EXIT

command -v objdump >/dev/null 2>&1 || { echo "FAIL: objdump is required for FMA=0 check" >&2; exit 1; }

CFLAGS_BASE="-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin"

gcc $CFLAGS_BASE -O0 "$SRC" -o "$WORK_DIR/cert_O0"
gcc $CFLAGS_BASE -O2 "$SRC" -o "$WORK_DIR/cert_O2"
gcc $CFLAGS_BASE -O1 -fsanitize=undefined,address -fno-sanitize-recover=all "$SRC" -o "$WORK_DIR/cert_ubsan"

objdump -d "$WORK_DIR/cert_O2" > "$WORK_DIR/disasm_O2.txt"
if grep -qiE '\bv?fn?m(add|sub)\w*' "$WORK_DIR/disasm_O2.txt"; then
    echo "FAIL: FMA instructions detected in cert_O2" >&2
    grep -iE '\bv?fn?m(add|sub)\w*' "$WORK_DIR/disasm_O2.txt" >&2
    exit 1
fi

"$WORK_DIR/cert_O0" > "$WORK_DIR/out_O0.txt"
"$WORK_DIR/cert_O2" > "$WORK_DIR/out_O2.txt"
"$WORK_DIR/cert_ubsan" > "$WORK_DIR/out_ubsan.txt"

SHA_O0=$(sha256sum "$WORK_DIR/out_O0.txt" | awk '{print $1}')
SHA_O2=$(sha256sum "$WORK_DIR/out_O2.txt" | awk '{print $1}')
SHA_UB=$(sha256sum "$WORK_DIR/out_ubsan.txt" | awk '{print $1}')

if [ "$SHA_O0" != "$SHA_O2" ] || [ "$SHA_O0" != "$SHA_UB" ]; then
    echo "FAIL: optimization parity mismatch ($SHA_O0 vs $SHA_O2 vs $SHA_UB)" >&2
    exit 1
fi

# Assert passing unsabotaged control and failing sabotaged mutants explicitly
"$WORK_DIR/cert_O2" >/dev/null
control_rc=$?
test "$control_rc" -eq 0 || exit 1
for m in drop_first_R_term shift_descent_index omit_robin_penalty discard_switch_tie; do
    set +e
    "$WORK_DIR/cert_O2" --mutant "$m" >/dev/null 2>&1
    mutant_rc=$?
    set -e
    test "$mutant_rc" -ne 0 || exit 1
done

# Run paired sabotage controls across all three builds
"$WORK_DIR/cert_O0" --selftest > "$WORK_DIR/selftest_O0.txt"
"$WORK_DIR/cert_O2" --selftest > "$WORK_DIR/selftest_O2.txt"
"$WORK_DIR/cert_ubsan" --selftest > "$WORK_DIR/selftest_ubsan.txt"

SELFTEST_SHA0=$(sha256sum "$WORK_DIR/selftest_O0.txt" | awk '{print $1}')
SELFTEST_SHA2=$(sha256sum "$WORK_DIR/selftest_O2.txt" | awk '{print $1}')
SELFTEST_SHAUB=$(sha256sum "$WORK_DIR/selftest_ubsan.txt" | awk '{print $1}')
if [ "$SELFTEST_SHA0" != "$SELFTEST_SHA2" ] || [ "$SELFTEST_SHA0" != "$SELFTEST_SHAUB" ]; then
    echo "FAIL: selftest optimization parity mismatch" >&2
    exit 1
fi

cat "$WORK_DIR/out_O2.txt"
cat "$WORK_DIR/selftest_O2.txt"
echo "COMPILER: $(gcc --version | head -n 1)"
echo "C99_FLAGS: $CFLAGS_BASE"
echo "FMA=0"
echo "-O0 == -O2 (sha256: $SHA_O0, UBSan+ASan: $SHA_UB)"
