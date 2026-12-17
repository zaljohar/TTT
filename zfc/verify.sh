#!/usr/bin/env bash
# Run from a checkout of the zfc branch with Lean and the Mathlib cache installed.
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}" LEAN_ABORT_ON_PANIC=1
ulimit -c 0
ulimit -s 131072
args=()
case "${1:-}" in
  "") ;;
  --trusted-local) args=(--trusted-local) ;;
  *) echo 'Usage: bash verify.sh [--trusted-local]' >&2; exit 2 ;;
esac
[[ $# -le 1 ]]
if [[ -n "${CI:-}" && ${#args[@]} != 0 ]]; then exit 2; fi
out=$(mktemp -d "$PWD/recheck.XXXXXXXX")
echo "Evidence directory $out"
exec > >(tee "$out/verification.log") 2>&1
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
lean --version | tee "$out/toolchain.log"
grep -Fq 'version 4.36.0,' "$out/toolchain.log"
grep -Fq '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' "$out/toolchain.log"
lake --version
(cd "$prefix/bin" && sha256sum -c "$OLDPWD/TOOLS.sha256") | tee "$out/tools.log"
verify_inputs() {
  sha256sum --quiet -c SOURCE.sha256
  sha256sum --quiet -c AUDIT.sha256
  grep -E '  (ZF[/.]|Direct[/.]|lakefile.toml|lake-manifest.json|lean-toolchain|checks/)' ARCHIVE.sha256 | cmp - SOURCE.sha256
  grep -E '  (proof/|formulas/)' ARCHIVE.sha256 | cmp - GENERATED.sha256
  test "$(find ZF -type f -name '*.lean' | wc -l)" = 234
  test "$(find Direct -type f -name '*.lean' | wc -l)" = 43
  if [[ -f ../Direct.lean ]]; then
    diff -qr Direct ../Direct
    for f in Direct.lean lake-manifest.json lean-toolchain; do cmp "$f" "../$f"; done
  fi
}
verify_inputs
echo 'PASS archived source hashes, checker hashes, dependencies and audit inputs.'
if ! lake build ZF >"$out/build.log" 2>&1; then tail -50 "$out/build.log"; exit 1; fi
tail -1 "$out/build.log"
if grep -Ei 'declaration uses .sorry.|^error:|PANIC' "$out/build.log"; then exit 1; fi
export LEAN_NUM_THREADS=1
mkdir -p proof formulas
lake env lean -t 0 -j1 --run checks/Inspect.lean formulas | tee "$out/inspect.log"
test "$(find formulas -name '*.prefix' | wc -l)" = 7
bash checks/export.sh proof/end-to-end.ndjson | tee "$out/export.log"
sha256sum -c GENERATED.sha256 | tee "$out/digests.log"
echo 'PASS proof export and seven closed sentences match the archived hashes.'
python3 checks/source.py | tee "$out/source.log"
python3 checks/ExportAudit.py proof/end-to-end.ndjson | tee "$out/export-audit.log"
test "$(grep -c 'has exact type' "$out/export-audit.log")" = 8
lake env lean -t 0 -j1 checks/Endpoint.lean | tee "$out/endpoint.log"
lake env lean -t 0 -j1 checks/Check.lean >"$out/check.log" 2>&1 || { tail -60 "$out/check.log"; exit 1; }
grep 'depends on axioms' "$out/check.log"
lake env lean -t 0 -j1 --run checks/Dependencies.lean | tee "$out/dependencies.log"
test "$(grep -c '^PASS ' "$out/dependencies.log")" = 52
echo 'PASS 52 named dependency checks.'
lake env lean -t 0 -j1 -R checks -o "$out/Semantic.olean" checks/Semantic.lean | tee "$out/semantic.log"
lake env lean -t 0 -j1 --run checks/Whole.lean "$out" | tee "$out/whole.log"
test "$(grep -c '^PASS ZF.SemanticAudit\.' "$out/whole.log")" = 7
bash checks/Hostile.sh "$out"
bash checks/Negative.sh | tee "$out/negative.log"
test "$(grep -c '^PASS  Rejected by type mismatch' "$out/negative.log")" = 10
echo 'PASS ten invalid source inferences rejected.'
echo 'Starting fresh replay of the imported environment.'
lake env leanchecker --fresh --verbose ZF 2>&1 | tee "$out/replay.log"
echo 'PASS fresh kernel replay of ZF.' | tee -a "$out/replay.log"
bash checks/comparator/verify.sh "$out/comparator" "$PWD/proof/end-to-end.ndjson" "${args[@]}" | tee "$out/comparison.log"
if grep -i 'PANIC' "$out/comparator/combined.log"; then exit 1; fi
python3 checks/Controls.py proof/end-to-end.ndjson "$out/controls" | tee "$out/corruption.log"
verify_inputs
sha256sum -c --quiet GENERATED.sha256
echo 'PASS ZFC verification, five locks, seven semantic audits and adversarial controls.' | tee "$out/success.txt"
