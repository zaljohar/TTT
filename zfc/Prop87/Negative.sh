#!/usr/bin/env bash
# Invalid attempted inferences. Require a Lean type mismatch at each named test.
set -euo pipefail
out=$1
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
file="$tmp/Negative.lean"
printf '%s\n' 'import Prop87' 'open Cardinal Ordinal ZF.TypeCardinal' >"$file"
labels=()
test_rejected() {
  labels+=("$1")
  printf 'example : %s := %s\n' "$2" "$3" >>"$file"
}
test_rejected 'replace the palette by the countable basic colours' \
  'palette.card = ℵ₀' 'basic_card'
test_rejected 'start the extra colours one ray too early' \
  '(extra 0).card = beth 1' 'extra_card 0'
test_rejected 'substitute time one for time zero' \
  '(slice 0).card = beth (ω + 1)' 'slice_card 1'
test_rejected 'omit the new powerset at the next slice' \
  '∀ t : ℕ, (slice (t+1)).card = beth (ω + t)' 'slice_card'
test_rejected 'identify the first slice with the whole carrier' \
  '(slice 0).card = beth (ω * 2)' 'carrier_card'
test_rejected 'reverse ordinal multiplication' \
  'carrier.card = beth (2 * ω)' 'carrier_card'
test_rejected 'substitute the four-block witness bound as a type size' \
  'carrier.card = beth (ω * 4)' 'carrier_card'
test_rejected 'replace a supported rank by a time fibre' \
  '∀ t : ℕ, #(Direct.realRays.Rank ∅ t) = beth (ω + t)' 'Direct.Realization.card_slice'
test_rejected 'use an external cardinal computation as a pure ZFC derivation' \
  'ZF.Proves ZF.PureZFC ZF.Beth.Construction' 'proposition_8_7'
test_rejected 'infer a model of ZFC from the bounded graph instance' \
  'ZF.Models ZF.BethCalibration.Concrete.structureOn' 'concrete_graph'
rc=0
log="$out/negative-details.log"
lean -t 0 -j1 "$file" >"$log" 2>&1 || rc=$?
if [[ $rc != 1 ]] || [[ $(grep -c 'error:' "$log") != "${#labels[@]}" ]]; then
  cat "$log"
  exit 1
fi
for i in "${!labels[@]}"; do
  if ! grep -Eqi "Negative[.]lean:$((i+3)):[0-9]+: error: Type mismatch" "$log"; then
    cat "$log"
    exit 1
  fi
  echo "PASS  Rejected by type mismatch  ${labels[$i]}"
done
