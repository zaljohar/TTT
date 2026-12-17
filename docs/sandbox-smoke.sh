#!/usr/bin/env bash
# Isolate the platform's sandbox capability from the TTT project.
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p work/smoke
cd work/smoke
echo 'theorem smoke : True := by sorry' > SmokeA.lean
echo 'theorem smoke : True := True.intro' > SmokeB.lean
echo '{"challenge_module":"SmokeA","solution_module":"SmokeB","theorem_names":["smoke"],"permitted_axioms":["propext","Quot.sound","Classical.choice"]}' > comparator.json
for n in SmokeA SmokeB; do
  lean -o "$n.olean" "$n.lean"
  LEAN_PATH="$PWD" leanexport "$n" -- Quot Quot.mk Quot.lift Quot.ind smoke \
    propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd \
    Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft \
    Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk \
    Char optParam autoParam semiOutParam outParam > "$n.ndjson"
done
lake comparator --challenge-from-export "$PWD/SmokeA.ndjson" \
  --solution-from-export "$PWD/SmokeB.ndjson"
