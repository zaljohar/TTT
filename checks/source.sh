#!/usr/bin/env bash
# Called under lake env by verify.sh from the project root.
set -euo pipefail
out="$1"
test -n "${LEAN_PATH:-}"
lean -t 0 Audit.lean > "$out/goal-types.txt"
grep -F "'Direct.end_to_end' depends on axioms" "$out/goal-types.txt"
lean -t 0 --run Replay.lean > "$out/routes.log"
grep '^PASS' "$out/routes.log" | cut -d '|' -f1
for test in Spec Hostile Supports SameModel Stages Reductions; do
  if ! lean -t 0 "checks/$test.lean" > "$out/$test.log" 2>&1; then
    cat "$out/$test.log"; exit 1
  fi
  count=$(grep -c '^#print axioms' "checks/$test.lean")
  actual=$(grep -cE 'depends on axioms|does not depend on any axioms' "$out/$test.log")
  [[ $count -gt 0 && "$actual" == "$count" ]]
  if grep -E 'sorryAx|failed|error:|warning:.*sorry' "$out/$test.log"; then exit 1; fi
  echo "PASS $test ($actual axiom reports)"
done
python3 checks/profiles.py | tee "$out/profiles.log"
for tool in Export36 Audit36; do
  lean -t 0 -c "$out/$tool.c" "checks/$tool.lean"
  leanc -o "$out/$tool" "$out/$tool.c" -lLeanExport
done
"$out/Export36" Direct > "$out/proof.ndjson" 2> "$out/root-names.log"
{ echo Direct; find Direct -name '*.lean' -type f | sed -e 's/\.lean$//' -e 's|/|.|g'; } | LC_ALL=C sort > "$out/modules.expected"
sed -n 's/^MODULE //p' "$out/root-names.log" | LC_ALL=C sort > "$out/modules.log"
diff -u "$out/modules.expected" "$out/modules.log"
"$out/Audit36" "$out/proof.ndjson" checks/targets.txt Direct | tee "$out/coverage.log"
sha256sum "$out/proof.ndjson"
if cmp -s frozen/proof.ndjson "$out/proof.ndjson"; then
  echo 'The rebuilt export is byte-identical to the supplied proof export.'
else
  echo 'Export bytes differ. Checking frozen export against rebuilt kernel declarations.'
  "$out/Audit36" frozen/proof.ndjson checks/targets.txt Direct | tee "$out/frozen-coverage.log"
fi
