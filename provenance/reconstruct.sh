#!/usr/bin/env bash
# Run after building Direct. The temporary challenge is outside the proof library.
set -euo pipefail
cd "$(dirname "$0")/.."
D=$PWD
sha256sum --quiet -c INPUTS.sha256
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_ABORT_ON_PANIC=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
test -s .lake/build/lib/lean/Direct.olean
w=$(mktemp -d "$PWD/recheck.XXXXXXXX")
echo "Reconstructing sources in $w"
python3 provenance/freeze.py "$w"
for name in solution spec; do
  (cd "$w/$name"; patch -p1 --fuzz=0 --batch < "$D/frozen/lean436-compat.patch"
   cp "$D"/{lake-manifest.json,lakefile.toml,lean-toolchain} .
   mkdir .lake
   ln -s "$D/.lake/packages" .lake/packages)
done
diff -ru "$w/solution/Direct" Direct
cmp "$w/solution/Direct.lean" Direct.lean
echo "PASS 44 proof modules reproduced by applying the supplied patch to the original release."
SPEC="$w/spec"
(cd "$SPEC"; lake build > "$w/challenge-build.log" 2>&1 || { tail -30 "$w/challenge-build.log"; exit 1; })
cd "$w"
mapfile -t targets < "$D/checks/targets.txt"
python3 - "${targets[@]}" <<'PY'
import json, sys
cfg = json.load(open("../checks/comparator.json"))
assert len(set(sys.argv[1:])) == 27 and cfg["theorem_names"] == sys.argv[1:]
assert cfg["definition_names"] == []
assert cfg["permitted_axioms"] == ["propext", "Classical.choice", "Quot.sound"]
PY
# Same list and order as builtinTargets and primitiveTargets in Lake/CLI/Check.lean.
decls=(Quot Quot.mk Quot.lift Quot.ind "${targets[@]}" propext Classical.choice Quot.sound
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
set_paths() {
  local project="$1"
  LEAN_PATH="$project/.lake/build/lib/lean"
  test -s "$LEAN_PATH/Direct.olean"
  for dir in "$project"/.lake/packages/*; do
    LEAN_PATH="$LEAN_PATH:$dir/.lake/build/lib/lean"
  done
  export LEAN_PATH
}
lean --version | grep 'version 4.36.0,'
lake --version
# Elan does not provide a leanexport shim; use the pinned Lean toolchain.
export PATH="$(lean --print-prefix)/bin:$PATH"
command -v leanexport >/dev/null
mkdir -p work/altered
set_paths "$SPEC"
leanexport Direct -- "${decls[@]}" > work/spec.ndjson
(
  cd work/altered
  sed 's/¬ DB.Derives \[\] .bot := by sorry/True := by sorry/' "$SPEC/Direct.lean" > Altered.lean
  grep -q 'True := by sorry' Altered.lean
  if cmp -s "$SPEC/Direct.lean" Altered.lean; then exit 1; fi
  lean -o Altered.olean Altered.lean
  LEAN_PATH="$PWD:$LEAN_PATH" leanexport Altered -- "${decls[@]}" > ../altered.ndjson
)
cmp work/spec.ndjson "$D/frozen/statements.ndjson"
cmp work/altered.ndjson "$D/frozen/altered-control.ndjson"
sha256sum work/{spec,altered}.ndjson
echo "PASS both challenge files reproduced byte for byte."
