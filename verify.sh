#!/usr/bin/env bash
# The default runs Lake Comparator in its own sandbox. The opt-in local
# export mode is intended only for these trusted inputs on restricted systems.
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_ABORT_ON_PANIC=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
ulimit -s 65536
mode=full
sandbox=()
for option in "$@"; do
  case "$option" in
    --replay-only) mode=replay ;;
    --trusted-local) sandbox=(--inadvisably-no-sandbox) ;;
    *) echo 'Usage: bash verify.sh [--replay-only] [--trusted-local]' >&2; exit 2;;
  esac
done
lean --version
lean --version | grep -Fq 'version 4.36.0,'
sha256sum --quiet -c INPUTS.sha256
out=$(mktemp -d "$PWD/recheck.XXXXXXXX")
echo "Writing logs to $out"
proof="$PWD/frozen/proof.ndjson"
if [ "$mode" = full ]; then
  if ! lake build >"$out/build.log" 2>&1; then tail -40 "$out/build.log"; exit 1; fi
  tail -1 "$out/build.log"
  if grep -Ei 'declaration uses .sorry.|^error:' "$out/build.log"; then exit 1; fi
  lake env bash checks/source.sh "$out" | tee "$out/source.log"
  proof="$out/proof.ndjson"
fi
comparator() {
  lake comparator --config "$PWD/checks/comparator.json" "${sandbox[@]}" \
    --challenge-from-export "$1" --solution-from-export "$2" "${@:3}"
}
reject() {
  local log="$1" spec="$2" solution="$3" expected="$4" rc=0
  comparator "$spec" "$solution" >"$out/$log.log" 2>&1 || rc=$?
  if [[ $rc != 1 ]] || ! grep -Fq "$expected" "$out/$log.log"; then
    cat "$out/$log.log"; echo "Unexpected result in $log" >&2; exit 1
  fi
  echo "PASS $log rejected"
}
spec="$PWD/frozen/statements.ndjson"
reject altered-conclusion "$PWD/frozen/altered-control.ndjson" "$proof" "Challenge and solution theorem statement do not match: 'Direct.end_to_end'"
reject admitted-proof "$spec" "$spec" "Illegal axiom detected: 'sorryAx'"
comparator "$spec" "$proof" --paranoid 2>&1 | tee "$out/combined.log"
grep -Fq 'Your solution is okay!' "$out/combined.log"
test "$(grep -c 'kernel accepts the solution' "$out/combined.log")" = 6
python3 provenance/deny_choice.py | tee "$out/deny-choice.log"
python3 checks/check_export.py "$proof" "$out/controls" --break-proof | tee "$out/rejection.log"
sha256sum --quiet -c INPUTS.sha256
echo "PASS $mode. All six kernels accepted the proof and rejected the damaged term."
