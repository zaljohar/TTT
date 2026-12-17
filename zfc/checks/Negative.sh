#!/usr/bin/env bash
# These are tests of particular invalid inferences, not unprovability tests.
set -euo pipefail
cd "$(dirname "$0")/.."
tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT
test_rejected() {
  local label="$1" goal="$2" term="$3"
  cat >"$tmpdir/Negative.lean" <<END
import ZF
open ZF ZF.Code ZF.Code.Route
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
example : $goal := $term
END
  if lake env lean -t 0 -j1 "$tmpdir/Negative.lean" >"$tmpdir/diagnostic" 2>&1; then
    echo "UNEXPECTED ACCEPTANCE $label"
    exit 1
  fi
  if ! grep -qi 'type mismatch' "$tmpdir/diagnostic"; then
    cat "$tmpdir/diagnostic"
    exit 1
  fi
  printf 'PASS  Rejected by type mismatch  %s\n' "$label"
}
test_rejected 'external consistency as a ZFC derivation' 'Goal' 'checked_external'
test_rejected 'omitting Assembly and Transfer' 'Goal' 'Route.conditional'
test_rejected 'replacing the universal internal bound by an external family' \
  'Proves PureZFC ZF.Code.Finite.AllBounds' 'zfc_each_bound'
test_rejected 'using the target definition as a proof' 'Proves PureZFC NFConsistency' 'Goal'
test_rejected 'using only Transfer' 'Proves PureZFC NFConsistency' 'pure_transfer'
test_rejected 'using only Assembly' 'Proves PureZFC NFConsistency' 'pure_assembly'
test_rejected 'dropping the hereditary estimate' 'Proves PureZFC Beth.BoundedExistence' 'Beth.pure_nf_model'
test_rejected 'substituting a cardinal computation for a ZFC proof' 'Proves PureZFC Beth.Construction' 'BethCardinal.four'
test_rejected 'reversing the input and output of Transfer' 'Proves PureZFC (.imp WitnessExistence TTTModel)' 'pure_transfer'
test_rejected 'turning the consistency proof into a derivation of falsity' 'Proves PureZFC .bot' 'ZF.zfc_proves_con_nf'
