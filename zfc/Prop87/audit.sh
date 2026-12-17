#!/usr/bin/env bash
# Run from zfc after compiling the proof module Prop87.
set -euo pipefail
[[ $# == 1 ]] || { echo 'Usage: bash Prop87/audit.sh OUTPUT_DIRECTORY' >&2; exit 2; }
mkdir -p "$1"
out=$(cd "$1" && pwd)
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1
ulimit -c 0
ulimit -s 131072
export PATH="$(lean --print-prefix)/bin:$PATH"
LEAN_PATH=$(lake env printenv LEAN_PATH)
export LEAN_PATH
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
opts=(-t 0 -j1 -DwarningAsError=true)
lean "${opts[@]}" -R Prop87 -o "$out/Semantic.olean" Prop87/Semantic.lean | tee "$out/semantic.log"
lean "${opts[@]}" --run Prop87/Audit.lean "$out" | tee "$out/whole.log"
test "$(grep -c '^PASS endpoint ' "$out/whole.log")" = 11
test "$(grep -c '^PASS ZF.TypeCardinal.Audit\.' "$out/whole.log")" = 7
# Inject a declaration that is absent from every target's dependency closure.
cp Prop87/Semantic.lean "$tmp/Semantic.lean"
printf '\naxiom prop87HostileControl : False\n' >>"$tmp/Semantic.lean"
lean "${opts[@]}" -R "$tmp" -o "$tmp/Semantic.olean" "$tmp/Semantic.lean" >"$out/hostile-build.log" 2>&1
rc=0
lean "${opts[@]}" --run Prop87/Audit.lean "$tmp" >"$out/hostile.log" 2>&1 || rc=$?
if [[ $rc != 1 ]] || ! grep -Fq 'Local axiom prop87HostileControl' "$out/hostile.log"; then
  cat "$out/hostile.log"
  exit 1
fi
echo 'PASS Proposition 8.7 scan rejected an unused local axiom.'
bash Prop87/Negative.sh "$out" | tee "$out/negative.log"
test "$(grep -c '^PASS  Rejected by type mismatch' "$out/negative.log")" = 10
echo 'PASS Proposition 8.7 rejected ten invalid inferences.'
