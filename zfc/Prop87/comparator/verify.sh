#!/usr/bin/env bash
# Run from the ZFC project root, after building and exporting Prop87.
# The isolated challenge intentionally admits the eleven required statements.
# Its .olean files are never put on the solution's search path.
set -euo pipefail
if (( $# < 2 || $# > 3 )); then
  echo 'Usage: bash Prop87/comparator/verify.sh OUTPUT_DIRECTORY PROOF_EXPORT [--trusted-local]' >&2
  exit 2
fi
sandbox=()
case "${3:-}" in
  "") ;;
  --trusted-local) sandbox=(--inadvisably-no-sandbox) ;;
  *) echo 'Only --trusted-local is accepted as a third argument.' >&2; exit 2 ;;
esac
if [[ -n "${CI:-}" && ${#sandbox[@]} -ne 0 ]]; then
  echo 'CI requires the comparator sandbox.' >&2
  exit 2
fi
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
ulimit -s 131072
ulimit -c 0
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1"
out=$(cd "$1" && pwd)
proof=$(realpath -e "$2")
prefix=$(lean --print-prefix)
libpath=$(lake env printenv LEAN_PATH)
lean --version | grep -F 'version 4.36.0,'
test -x "$prefix/bin/leanexport"
test -x "$prefix/bin/nanoda_bin"
mapfile -t targets < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["theorem_names"],sep="\n")' "$here/comparator.json")
test "${#targets[@]}" = 11
printf '%s\n' "${targets[@]}" | cmp - "$here/../targets.txt"
echo 'Reconstructing the eleven-statement Proposition 8.7 comparator challenge.'
make_export() (
  local name=$1
  local source="$here/Challenge.lean.in"
  local temp
  temp=$(mktemp -d "$out/.challenge.XXXXXXXX")
  trap 'rm -rf -- "$temp"' EXIT
  cd "$temp"
  if [[ "$name" == altered-control ]]; then
    # Change only the carrier conclusion of the main set-theoretic proposition.
    sed 's/^    carrier\.card = beth (ω \* 2) := by sorry$/    carrier.card = beth (ω * 4) := by sorry/' "$source" > Challenge.lean
    if cmp -s "$source" Challenge.lean; then echo 'Mutation failed.' >&2; exit 1; fi
  else
    cp "$source" Challenge.lean
  fi
  export LEAN_PATH="$temp:$libpath"
  "$prefix/bin/lean" -j1 -o Challenge.olean Challenge.lean
  "$prefix/bin/leanexport" Challenge -- Quot Quot.mk Quot.lift Quot.ind \
    propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd \
    Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight \
    String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam \
    autoParam semiOutParam outParam "${targets[@]}" > "$out/$name.ndjson"
)
for name in statements altered-control; do
  make_export "$name" >"$out/$name.build.log" 2>&1 || { cat "$out/$name.build.log"; exit 1; }
done
(cd "$out" && sha256sum -c "$here/Challenge.sha256" && sha256sum statements.ndjson altered-control.ndjson) | tee "$out/challenge.log"
echo 'PASS both reference exports match their pinned SHA-256 digests.'
compare() {
  lake comparator --config "$here/comparator.json" "${sandbox[@]}" \
    --challenge-from-export "$1" --solution-from-export "$2" "${@:3}"
}
reject() {
  local name="$1" expected="$4" rc=0
  compare "$2" "$3" >"$out/$name.log" 2>&1 || rc=$?
  if [[ $rc != 1 ]] || ! grep -Fq "$expected" "$out/$name.log"; then
    cat "$out/$name.log"
    echo "Unexpected comparator response in $name" >&2
    exit 1
  fi
  echo "PASS $name rejected with the expected diagnostic."
}
reject altered-conclusion "$out/altered-control.ndjson" "$proof" "Challenge and solution theorem statement do not match: 'ZF.TypeCardinal.proposition_8_7'"
reject admitted-proof "$out/statements.ndjson" "$out/statements.ndjson" "Illegal axiom detected: 'sorryAx'"
python3 "$here/../../checks/comparator/deny_choice.py" "$proof" | tee "$out/deny-choice.log"
compare "$out/statements.ndjson" "$proof" --paranoid 2>&1 | tee "$out/combined.log"
grep -Fq 'Your solution is okay!' "$out/combined.log"
if grep -i 'PANIC' "$out/combined.log"; then exit 1; fi
for kernel in 'Lean default' 'Lean paranoid' lean4lean nanoda con-leche con-ron; do
  grep -Fxq "$kernel kernel accepts the solution" "$out/combined.log"
done
echo 'PASS Lake Comparator matched eleven Proposition 8.7 statements and all six kernels accepted the proof.'
