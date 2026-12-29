#!/usr/bin/env bash
set -euo pipefail

# Cross-platform 6-gate clean-room verifier for VerifyOrderedRationalPairs
# Usage: ./verify_all.sh [TOOLS_DIR]
# Requires: Lean 4 v4.33.1 (via elan) and Python 3.

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TOOLS_DIR="${1:-$ROOT_DIR/tools}"
PYTHON_BIN="${PYTHON_BIN:-python3}"
if ! command -v "$PYTHON_BIN" >/dev/null 2>&1; then
  PYTHON_BIN="python"
fi

cd "$ROOT_DIR"
mkdir -p out

echo "=== Clean-room 6-gate audit (root: $ROOT_DIR, tools: $TOOLS_DIR) ==="

# Gate 0: Verify immutable source/audit hashes against MANIFEST_SHA256.txt (if present)
if [ -f "MANIFEST_SHA256.txt" ]; then
  echo "[Gate 0] Checking immutable source & audit SHA-256 hashes..."
  "$PYTHON_BIN" -I - <<'PY'
import hashlib, pathlib, sys
root = pathlib.Path(".")
immutable = {
    "lean-toolchain",
    "lakefile.toml",
    "AuditOrderedPairs.lean",
    "AuditControl.lean",
    "NatOpsControl.lean",
    "OrderedRationalPairs/Core.lean",
    "OrderedRationalPairs/QRat.lean",
    "OrderedRationalPairs/QPair.lean",
    "OrderedRationalPairs/Obstruction.lean",
    "OrderedRationalPairs/QQuad.lean",
    "OrderedRationalPairs/BiquadraticObstruction.lean",
}
expected = {}
for line in (root / "MANIFEST_SHA256.txt").read_text(encoding="utf-8").splitlines():
    line = line.strip()
    if not line or line.startswith("#"):
        continue
    parts = line.split()
    if len(parts) >= 4:
        expected[parts[-1]] = parts[0].lower()
missing = [p for p in sorted(immutable) if p not in expected]
if missing:
    print("FAIL: missing from MANIFEST_SHA256.txt:", missing)
    sys.exit(1)
for rel in sorted(immutable):
    actual = hashlib.sha256((root / rel).read_bytes()).hexdigest().lower()
    if actual != expected[rel]:
        print(f"FAIL: SHA-256 mismatch on {rel}\n  expected: {expected[rel]}\n  actual:   {actual}")
        sys.exit(1)
print(f"PASS: all {len(immutable)} immutable source/audit files match MANIFEST_SHA256.txt")
PY
fi

# Gate 1: Fresh clean-room lake build -v
echo "[Gate 1] Deleting .lake and running fresh lake build -v..."
rm -rf .lake lake-manifest.json
TS_UTC="$(date -u +"%Y-%m-%dT%H:%M:%SZ")"
{
  echo "=== lake build -v (fresh: no .lake existed), UTC $TS_UTC"
  lake --version
  lake build -v
  echo "lake build exit $?"
} > out/01_build.txt 2>&1
grep -q "Build completed successfully" out/01_build.txt

# Gate 2: Per-module diagnostics
echo "[Gate 2] Checking per-module diagnostics..."
MOD_FILES=(
  "OrderedRationalPairs/Core.lean"
  "OrderedRationalPairs/QRat.lean"
  "OrderedRationalPairs/QPair.lean"
  "OrderedRationalPairs/Obstruction.lean"
  "OrderedRationalPairs/QQuad.lean"
  "OrderedRationalPairs/BiquadraticObstruction.lean"
)
: > out/02_diagnostics.txt
for f in "${MOD_FILES[@]}"; do
  {
    echo "=== lake env lean $f"
    DIAG="$(lake env lean "$f" 2>&1)"
    RC=$?
    if [ -n "$DIAG" ]; then
      echo "$DIAG"
      echo "FAIL: unexpected diagnostic in $f" >&2
      exit 1
    fi
    echo "exit $RC"
  } >> out/02_diagnostics.txt
done

# Gate 3: Kernel collectAxioms across every constant
echo "[Gate 3] Running kernel collectAxioms audit..."
{
  echo "=== lake env lean AuditOrderedPairs.lean"
  lake env lean AuditOrderedPairs.lean 2>&1
  echo "exit $?"
} > out/03_kernel_audit.txt
cat out/03_kernel_audit.txt
grep -q "TOTAL: 978 constants, with axioms: 0" out/03_kernel_audit.txt

# Gate 4: Kernel positive control
echo "[Gate 4] Running kernel positive control..."
{
  echo "=== lake env lean AuditControl.lean"
  lake env lean AuditControl.lean 2>&1
  echo "exit $?"
} > out/04_kernel_control.txt
grep -q "control Classical.em: #\[propext, Classical.choice, Quot.sound\]" out/04_kernel_control.txt
grep -q "control funext: #\[Quot.sound\]" out/04_kernel_control.txt
grep -q "control Nat.add_right_cancel: #\[propext\]" out/04_kernel_control.txt

# Gate 5: Lexical hygiene selftest + scan
echo "[Gate 5] Running lexical hygiene selftest and module scan..."
{
  echo "=== zero_axiom_hygiene.py --selftest"
  "$PYTHON_BIN" -I "$TOOLS_DIR/zero_axiom_hygiene.py" --selftest 2>&1
  echo "exit $?"
  echo "=== zero_axiom_hygiene.py on OrderedRationalPairs (6 modules) + audit files"
  set +e
  "$PYTHON_BIN" -I "$TOOLS_DIR/zero_axiom_hygiene.py" \
    "${MOD_FILES[@]}" AuditOrderedPairs.lean AuditControl.lean 2>&1
  echo "exit $?"
  set -e
} > out/05_lexical.txt
grep -q "selftest: PASS (14 hits, 14 expected)" out/05_lexical.txt
"$PYTHON_BIN" -I "$TOOLS_DIR/zero_axiom_hygiene.py" "${MOD_FILES[@]}" AuditOrderedPairs.lean >/dev/null

# Gate 6: Kernel Expr NatOps positive control + all 6 modules (no --allow)
echo "[Gate 6] Running kernel Expr NatOps audit..."
lake build NatOpsControl >/dev/null 2>&1
MOD_NAMES=(
  "OrderedRationalPairs.Core"
  "OrderedRationalPairs.QRat"
  "OrderedRationalPairs.QPair"
  "OrderedRationalPairs.Obstruction"
  "OrderedRationalPairs.QQuad"
  "OrderedRationalPairs.BiquadraticObstruction"
)
{
  echo "=== positive control: NatOpsControl (must flag sampleNatSub)"
  set +e
  "$PYTHON_BIN" -I "$TOOLS_DIR/zero_axiom_natops.py" "$ROOT_DIR" NatOpsControl 2>&1
  RC_CTRL=$?
  echo "exit $RC_CTRL"
  set -e
  if [ "$RC_CTRL" -ne 1 ]; then
    echo "FAIL: NatOpsControl did not exit 1" >&2
    exit 1
  fi
  for m in "${MOD_NAMES[@]}"; do
    echo "=== $m, no --allow"
    "$PYTHON_BIN" -I "$TOOLS_DIR/zero_axiom_natops.py" "$ROOT_DIR" "$m" 2>&1
    echo "exit $?"
  done
} > out/06_natops.txt
grep -q "HIT      NatOpsControl.sampleNatSub Nat-operator HSub.hSub" out/06_natops.txt

echo "=== ALL 6 CLEAN-ROOM GATES PASSED (978 constants, 0 axioms, 0 NatOps, 0 lexical hits) ==="
