#!/usr/bin/env bash
# From the zfc project on the zfc branch, with the pinned Mathlib cache loaded.
set -euo pipefail
tools=$(cd "$(dirname "$0")" && pwd)
mkdir -p "${1:?Provide a fresh working directory}"
out=$(cd "$1" && pwd)
unset LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}" LEAN_ABORT_ON_PANIC=1
ulimit -s 131072
ulimit -c 0
lean --version | tee "$out/toolchain.log"
grep -Fq '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' "$out/toolchain.log"
sha256sum --quiet -c SOURCE.sha256
sha256sum --quiet -c AUDIT.sha256
sha256sum --quiet -c PROP87.sha256
lake build Direct ZF
export LEAN_NUM_THREADS=1
lib=.lake/build/lib/lean
mkdir -p "$lib/Prop87"
for mod in Prop87/{Sets,Count,Level,ReadGraph,Example,Results,Direct} Prop87; do
  lake env lean -j1 -t 0 -DwarningAsError=true -o "$lib/$mod.olean" "$mod.lean"
done
export TTT_GRAPH_ROWS="$out/rows.ndjson"
lake env lean -j1 -t 0 "$tools/Extract.lean"
test -s "$TTT_GRAPH_ROWS"
wc -l "$TTT_GRAPH_ROWS"
lake env lean -j1 -t 0 --run "$tools/ExportAll.lean" "$out/roots.ndjson" >"$out/safe.ndjson"
test -s "$out/roots.ndjson"
test -s "$out/safe.ndjson"
sha256sum "$out/"{rows,roots,safe}.ndjson
