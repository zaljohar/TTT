#!/usr/bin/env bash
# Check this supplement independently, preserving both original audit suites.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}" LEAN_ABORT_ON_PANIC=1
ulimit -s 131072
ulimit -c 0
args=()
case "${1:-}" in
  "") ;;
  --trusted-local) args=(--trusted-local) ;;
  *) echo 'Usage: bash Prop87/verify.sh [--trusted-local]' >&2; exit 2 ;;
esac
[[ $# -le 1 ]]
if [[ -n "${CI:-}" && ${#args[@]} != 0 ]]; then exit 2; fi
out=$(mktemp -d "$PWD/recheck.87.XXXXXXXX")
echo "Proposition 8.7 evidence directory $out"
exec > >(tee "$out/verification.log") 2>&1
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
lean --version | tee "$out/toolchain.log"
grep -Fq 'version 4.36.0,' "$out/toolchain.log"
grep -Fq '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' "$out/toolchain.log"
lake --version
verify_inputs() {
  sha256sum --quiet -c SOURCE.sha256
  sha256sum --quiet -c AUDIT.sha256
  sha256sum --quiet -c PROP87.sha256
  (cd "$prefix/bin" && sha256sum --quiet -c "$OLDPWD/TOOLS.sha256")
}
verify_inputs
python3 Prop87/validate.py screen
echo 'PASS pinned original inputs, Proposition 8.7 sources and six checker binaries'
if ! lake build ZF.BethRealization ZF.ReadBound Direct.Assembly Direct.Rays >"$out/build.log" 2>&1; then
  tail -70 "$out/build.log"; exit 1
fi
tail -1 "$out/build.log"
if grep -Ei 'declaration uses .sorry.|^error:|PANIC' "$out/build.log"; then exit 1; fi
export LEAN_NUM_THREADS=1
lib=.lake/build/lib/lean
mkdir -p "$lib/Prop87"
for mod in Prop87/{Sets,Count,Level,ReadGraph,Example,Results,Direct} Prop87; do
  echo "Checking $mod.lean"
  lake env lean -j1 -t 0 -DwarningAsError=true -o "$lib/$mod.olean" "$mod.lean"
done
lake env lean -j1 -t 0 -DwarningAsError=true Prop87/Verify.lean | tee "$out/statements.log"
mapfile -t targets < Prop87/targets.txt
lake env leanexport Prop87 -- Quot Quot.mk Quot.lift Quot.ind \
  propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod \
  Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat \
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam "${targets[@]}" > "$out/proof.ndjson"
python3 Prop87/validate.py proof "$out" | tee "$out/export.log"
bash Prop87/audit.sh "$out" | tee "$out/audits.log"
echo 'Starting fresh replay of the imported environment.'
lake env leanchecker --fresh --verbose Prop87 > "$out/replay.log" 2>&1 || { tail -50 "$out/replay.log"; exit 1; }
echo 'PASS fresh kernel replay of Prop87.' | tee -a "$out/replay.log"
bash Prop87/comparator/verify.sh "$out/comparator" "$out/proof.ndjson" "${args[@]}" | tee "$out/comparison.log"
python3 Prop87/replay.py "$out/proof.ndjson" "$out/controls" | tee "$out/corruption.log"
python3 Prop87/validate.py controls "$out"
verify_inputs
python3 Prop87/validate.py proof "$out"
echo 'PASS Proposition 8.7 verification, five locks, seven semantic audits and adversarial controls.' | tee "$out/success.txt"
