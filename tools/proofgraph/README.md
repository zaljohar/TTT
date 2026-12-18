# TTT proof explorer

[Direct](https://zaljohar.github.io/TTT/#overview) · [Quotient](https://zaljohar.github.io/TTT/#quotient/overview) · [Bounded ZFC](https://zaljohar.github.io/TTT/#zfc/overview) · [Assembly and Transfer](https://zaljohar.github.io/TTT/#assembly/overview) · [Joint theorem](https://zaljohar.github.io/TTT/#joint/overview) · [Proposition 8.7](https://zaljohar.github.io/TTT/#prop87/overview) · [Exact type size](https://zaljohar.github.io/TTT/#types/overview)

The interface and export reader adapt the [Hanson proof graph](https://github.com/zaljohar/HANSON-PROOF/tree/main/tools/proofgraph) to the Direct, ZFC and cardinality components of TTT. Viz.js renders Graphviz diagrams in the browser. The generated site contains its renderer and data. No remote service processes searches.

## Reading a graph

Select a node to see the full Lean name, type, explicit premises, axiom set and source. Double-click for direct references. **Used by** reverses the view within this graph. **Foundations** shows one shortest path to each reachable axiom. Press **/** to search across all the proof components and their library dependencies. Use the download button to save the current view as SVG.

The overview retains selected results from `routes.json`. An arrow points from a declaration to a dependency. A numbered arrow compresses a shortest chain of references. Select it to reveal each direct step. The overview removes arrows already explained through other selected results. The dependency view retains all direct references, including any omitted by that reduction. The titles and descriptions are editorial guides. The Lean type and checked references determine each formal claim.

The ZFC proof codes the object theory inside Lean. Its internal axioms are distinct from the foundational Lean constants shown in **Foundations**. A path can go through a type or structural rule as well as a proof term. Reachability alone does not establish mathematical necessity or historical influence.

## Reproducing the site

The [graph workflow](../../.github/workflows/proof-graph.yml) checks out `main` and a second checkout of `zfc` under `checked/`. It checks file hashes and compares every Direct source, the toolchain and the dependency manifest. It builds all components in the combined project on Lean 4.36.0.

1. `Extract.lean` starts with all safe, nonpartial declarations in the three project components, including private and generated constants. It follows their transitive closure and records type, value and structural links.
2. `ExportAll.lean` independently enumerates the module data and exports the kernel terms. `verify_export.py` reconstructs the direct edges and checks the roots, declaration kinds, every edge category, the closure and all project axiom sets. A name occurring in more than one module is counted once. The graph audit is separate from kernel replay and the mathematical audits.
3. `generate.py` checks each overview for reachability and computes the shortest paths. It pins the source links using both Git revisions. The [audit data](https://zaljohar.github.io/TTT/audit.json) records them. `smoke.py` checks the browser controls and source links.

To regenerate from the **TTT-graph-evidence** artifact, unpack it in `evidence/` at the repository root. With Python 3.10+ and Graphviz installed, run the following commands in the matching main checkout.

```sh
python3 tools/proofgraph/generate.py --data evidence --manifest lake-manifest.json --out site
python3 tools/proofgraph/smoke.py site/TTT-Proof-Explorer.html
```

The browser test uses Python Playwright and Chrome or Chromium. Set `CHROMIUM` to the browser executable if needed. The **TTT-proof-explorer** artifact contains the standalone HTML, the web files, a compressed declaration list, audit JSON, and seven pairs of overview and foundation diagrams in DOT and SVG.

The [published snapshot](https://github.com/zaljohar/TTT/tree/gh-pages) is kept separate from the sources. The workflow builds a candidate on main when the proof, graph generator or workflow changes. After a change confined to the zfc branch, run the graph workflow manually from main. To publish a reviewed candidate, put the contents of its site directory into the root of the gh-pages checkout, retain the empty `.nojekyll` file and commit normally. The workflow itself has read-only repository permissions.
