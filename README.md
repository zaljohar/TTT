# Tangled type theory and NF in Lean 4.36.0

Start with **AUDIT.md** for the verdict and qualifications. **Direct.lean** contains the joint theorem `Direct.end_to_end`. The evidence is under **records/**. The project pins Lean 4.36.0 and Mathlib v4.36.0. Keep `lake-manifest.json` unchanged.

## [Explore the proof graph](https://zaljohar.github.io/TTT/)

Start with [Direct.end_to_end](https://zaljohar.github.io/TTT/#overview), follow the [quotient proof](https://zaljohar.github.io/TTT/#quotient/overview), or [trace the Lean axioms](https://zaljohar.github.io/TTT/#foundation). For the internal ZFC proof, open the [bounded construction](https://zaljohar.github.io/TTT/#zfc/overview), [Assembly and Transfer](https://zaljohar.github.io/TTT/#assembly/overview) or the [joint theorem](https://zaljohar.github.io/TTT/#joint/overview). [Proposition 8.7](https://zaljohar.github.io/TTT/#prop87/overview) and the [exact type cardinality](https://zaljohar.github.io/TTT/#types/overview) have separate views.

[![Direct proof from the joint theorem to set images and stabilizers](https://zaljohar.github.io/TTT/direct.svg)](https://zaljohar.github.io/TTT/#overview)

Arrows point to dependencies. Select a numbered arrow in the explorer to expand the chain of direct references. Select a declaration for its Lean type and source, or use **Used by** to see which results depend on it. [Graph checks and reproduction](tools/proofgraph/) · [Offline ZIP](https://github.com/zaljohar/TTT/archive/refs/heads/gh-pages.zip) (extract and open `index.html`).

## Reproduce the run

Use a fresh extraction on x86-64 Linux or a compatible Linux environment with Bash, Git, Python 3.10 or later, GNU coreutils, patch and elan. Run from the folder containing this README. The commands expect the full Lean distribution, including its bundled checker executables. Dependency and toolchain downloads require network access on first use. The full build needs several gigabytes of free space.

```bash
sha256sum --quiet -c SHA256SUMS
lean --version
lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' Direct/*.lean | sort -u)
bash verify.sh
bash provenance/reconstruct.sh
```

The default Comparator run uses bubblewrap. It needs a host that allows the required Linux namespaces and network setup. If you trust the sources, tools and locally supplied exports and choose to reproduce the run made on the restricted host, the explicit command is `bash verify.sh --trusted-local`. This passes `--inadvisably-no-sandbox` to Lake Comparator. Lake prints a warning. This option does not provide process isolation. The preliminary build, export driver, test programs and separate checker invocations run directly on the host in either mode. Use a trusted checkout or an isolated disposable machine.

For a quicker check without building Mathlib, run `bash verify.sh --replay-only` after installing the pinned Lean toolchain. It checks the already supplied exports, statements and deliberate failures. The local option can also be combined with this mode. The full run adds the source build, dependency analysis, six Lean test files, finite stress tests, fresh export and comparison against the compiled environment.

Every verification run creates a fresh `recheck.*` directory. A successful full run ends with `PASS full. All six kernels accepted the proof and rejected the damaged term.` The reconstruction script separately extracts the issued 4.19 archive, checks its fixed hash, reapplies the compatibility patch and checks all 44 modules. It builds a temporary challenge with 27 deliberately omitted proofs and reproduces the two challenge exports. Warnings about `sorry` belong to this temporary challenge. No challenge module is imported into the proof.

## Inspect individual checks

```bash
lake build
lake env lean -t 0 Audit.lean
lake env lean -t 0 --run Replay.lean
lake env lean -t 0 checks/Spec.lean
python3 checks/profiles.py
python3 provenance/counts.py
ulimit -s 65536
python3 checks/check_export.py frozen/proof.ndjson standalone-logs
python3 checks/check_export.py frozen/proof.ndjson standalone-logs --break-proof
python3 provenance/deny_choice.py
```

The two standalone checker commands run the six executables directly. They use temporary files and leave the original export intact. The negative test deliberately provokes type errors. See AUDIT.md for the two unusual error-reporting behaviors. A crash by itself fails the test.

The optional GitHub Actions workflow uses the default sandbox and requires a runner that supports it. Place this folder's contents at the repository root to use it. The workflow has not been run on GitHub. The recorded tests are local.

## Evidence map

| Path | What to inspect |
| --- | --- |
| `records/rebuild/console.log` | Complete verification summary from the corrected test runner |
| `records/clean-build.log` | First project build using cached dependencies |
| `records/quick-replay.log` | Separate replay in a directory without a Mathlib checkout |
| `records/rebuild/goal-types.txt` and `routes.log` | Printed declarations, axioms and dependencies |
| `records/rebuild/combined.log` and `records/acceptance.log` | Combined Comparator run and standalone positive checks |
| `records/controls/` and `records/rebuild/controls/` | Individual checker outputs with input and executable digests |
| `checks/targets.txt`, `frozen/frozen-statements.txt` | The 27 named targets and original theorem headers |
| `docs/` and `checks/` | Detailed semantic reviews and executable tests |
| `records/original-4.19/` | Historical build, comparison and checker diagnostics on the earlier release |
| `records/harness/` | Earlier unsuccessful negative-test run retained for transparency |
| `frozen/proof.ndjson` | Only this export is the proposed solution |
| `frozen/statements.ndjson` and `frozen/altered-control.ndjson` | Challenge and deliberately incorrect challenge |

## What the result asserts

For the witnesses `E` and `f` of `Direct.end_to_end`, the sorts have a common external carrier ℕ. Each sort is treated as a separate copy. For all labels and elements the shift satisfies

```text
E (i + 1) (j + 1) (f x) (f y) ↔ E i j x y
```

Set `R x y := E 0 1 x (f y)`. This particular relation satisfies extensionality and comprehension for every stratified first-order formula, with parameters. All the model witnesses are classical. The proof gives no algorithm deciding membership.

| Declaration | Meaning |
| --- | --- |
| `Direct.ttt_exists` | An infinite model built from the graph, with all increasing reindexings of ℕ. No TTT or NF model is assumed. |
| `Direct.ttt_all_restrictions` | The same family works for all finite restrictions and every finite bound on the number of selected sorts. |
| `Direct.ttt4_exists n` and `Direct.ttt4_eight` | TTT⁴[n] for arbitrary n and its closed eight-tier instance. |
| `Direct.ttt_ordered L` | A fixed family for all finite selections from any linearly ordered type L, including infinite ordinals. |
| `Direct.shift_model` | From an inhabited TTT model, obtain a countably infinite model and a shift. |
| `Direct.ramsey_nf` and `Direct.nat_models` | The Ramsey construction, followed by type erasure and transport to ℕ. |
| `Direct.nf_exists` | A second reduction from the graph model by a finite-coordinate ultrafilter quotient. |
| `Direct.ramsey_consistent` and `Direct.nf_consistent` | Each reduction yields `¬ Direct.DB.Derives [] Direct.DB.Formula.bot` by soundness. |
| `Direct.end_to_end` | Joint theorem on ℕ, following the Ramsey route. |

### Reading the axioms

In `Direct/Syntax.lean` the assignment `t` gives positions in a selection and `s` reindexes those positions strictly increasingly. Equality requires equal positions. Membership raises the position by one. The valuations range over all parameters, and the existential case ranges over the full carrier of its sort. The comprehension witness is outside its defining formula. A formula uses only finitely many positions.

In `Direct/Finite.lean`, `FiniteTTT n d` has n available labels. Each selection uses at most d positions including the output. Thus the selection 0, 2, 5, 7 uses the links from 0 to 2, 2 to 5, and 5 to 7. The same relation for 0 to 2 is used in any other selection where these two positions are successive. A triangle using 0 to 2, 2 to 5 and 0 to 5 together falls outside this comprehension scheme. Supported subsets suffice for first-order comprehension. No full external power-set requirement is imposed.

The second presentation of NF in `Direct/Binders.lean` uses de Bruijn indices. Each bound variable can receive its own type locally. Satisfaction uses one untyped relation. The translation proves that this presentation follows from the named-variable scheme. In `Direct/Calculus.lean`, `DB.Derives` is classical natural deduction with equality and membership, capture-free substitution, extensionality and stratified comprehension. Its soundness theorem applies to every `DB.Model`.

## Map from the manuscript to the sources

All module names in the table are under `Direct/`.

| Draft pages | Where to look | Key step |
| --- | --- | --- |
| 1, 3 | Syntax, Chains, Support, Power, Semantics | Invariance with finite parameter supports and first-order comprehension. |
| 2 | Graph, GraphLaws, Framework, Rays | Construct the graph, extend partial isomorphisms, prove the size and shift properties, and instantiate `realRays`. |
| 3–4 | Locality, Shifts, Tower, Translation | Bound the supports, move on the required tails and transport membership across ranks. |
| 5–7 | Orbits, Coding, CodeTower, Matching | Count orbits, realize exact stabilizers and obtain the equivariant rank bijections. |
| 8–10 | Profiles, Atlas, Charts, Compatibility, Lifts | Compute offsets, fix the links, and compare the two support translations at a gap. |
| 11 | Restoration, Assembly, Model, Finite | Induct on the finite set of omissions. Use a common coordinate map at a shared endpoint. Pass to every finite selection. |
| 12 | Diagnostics, Ordered, Infinity | Check the rank-one exception and the matching obstruction. Extend the labels by an ultraproduct. Prove external infinitude. |
| 13 | Test, Ramsey, Compact, SatDef, Saturation, Partial, BackForth, Hull, RamseyRoute, Naturals | Prove finite ambiguity, obtain a shift and erase the types. |
| Additional reduction | Fubini, Collapse, Model | Prove the ultrafilter truth lemma, including existential witnesses, and use the shift on cylinder functions. |
| Object theory | Binders, Calculus | Verify the axiom formulas and derive syntactic consistency. |

### Implementation choices

* The graph uses independent time slices. Each vertex carries a tag and a predicate that codes permitted incidences with earlier vertices. Back-and-forth covers full slices. There are also two auxiliary rays indexed 0 and 1 with no split endpoint colours. The proofs establish the sizes and symmetries needed for the construction directly.
* `Rays.membership` fixes the graph model's links before the selection is chosen. The graph proof of `ttt_exists` uses neither compactness nor either NF reduction. The additional ordered-label corollary uses an ultrafilter over finite subsets of the order.
* The Ramsey argument uses an auxiliary one-sorted test language with one relation symbol per ordered pair of labels. Compactness is implemented by an ultraproduct over finite sets of tests. One countably saturated ultrapower supplies the witnesses needed in both directions. A countable hull closed under those choices supports a single back-and-forth bijection. The shifted countable model is then transported to ℕ.
* The two NF proofs share the TTT construction and the syntax. Their reductions are separate. The Ramsey route does not import the cylinder quotient.

