#!/usr/bin/env bash
set -euo pipefail
out=$1
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp checks/Semantic.lean "$tmp/Semantic.lean"
printf '\naxiom hostileControl : False\n' >> "$tmp/Semantic.lean"
lake env lean -t 0 -j1 -R "$tmp" -o "$tmp/Semantic.olean" "$tmp/Semantic.lean" >"$out/hostile-build.log" 2>&1
rc=0
lake env lean -t 0 -j1 --run checks/Whole.lean "$tmp" >"$out/hostile.log" 2>&1 || rc=$?
if [[ $rc != 1 ]] || ! grep -Fq 'Local axiom hostileControl' "$out/hostile.log"; then
  cat "$out/hostile.log"
  exit 1
fi
echo 'PASS whole-module scan rejected an unused local axiom.'
