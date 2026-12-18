# First-order ZFC proves the formal NF consistency sentence

[![ZFC audit](https://github.com/zaljohar/TTT/actions/workflows/zfc.yml/badge.svg?branch=zfc)](https://github.com/zaljohar/TTT/actions/workflows/zfc.yml?query=branch%3Azfc)

[ZF/EndToEnd.lean](ZF/EndToEnd.lean) proves the following theorem without premises.

```lean
theorem ZF.zfc_proves_con_nf :
  ZF.Proves ZF.PureZFC ZF.Code.NFConsistency
```

The repository root retains the original [Direct proof](../Direct.lean) and its own workflow. This subdirectory is a separate Lean project containing all 234 ZF modules. Its 44 Direct modules and pinned toolchain and dependency manifest match the parent project. The workflow checks their equality. Git stores their identical contents as shared objects.

## [Explore the ZFC proof graph](https://zaljohar.github.io/TTT/#zfc/overview)

Follow the [bounded proof](https://zaljohar.github.io/TTT/#zfc/overview), the [Assembly and Transfer derivation](https://zaljohar.github.io/TTT/#assembly/overview), or the [joint theorem and depth bounds](https://zaljohar.github.io/TTT/#joint/overview). Each numbered arrow expands into a chain of direct Lean references. The [foundation view](https://zaljohar.github.io/TTT/#zfc/foundation) traces the Lean axioms used by the formal derivation.

[![Dependencies of the bounded ZFC consistency proof](https://zaljohar.github.io/TTT/zfc.svg)](https://zaljohar.github.io/TTT/#zfc/overview)

## Read the proof

- [ProofRules](ZF/ProofRules.lean), [Theory](ZF/Theory.lean) and [TheoryPure](ZF/TheoryPure.lean) specify the Henkin proof predicate, axioms, and pure schemata with parameters. The derivation uses ordinary first-order ZFC. No inaccessible cardinal or existence of a ZFC model is a premise.
- [Assembly](ZF/Assembly.lean) and [Transfer](ZF/Transfer.lean) discharge the two sentences for the first route, yielding `ZF.Code.Route.zfc_con_nf`. Transfer uses streams and an ultrafilter quotient.
- [BethProof](ZF/BethProof.lean) and [EndToEnd](ZF/EndToEnd.lean) give the second route through a bounded construction and internal soundness. Four iterations of the union of finite power-set stages give the hereditary bound associated with $\beth_{\omega\cdot4}$. The bound applies to the specified construction data. The statement does not assert that the entire hereditary-size class models ZFC. [ReadBound](ZF/ReadBound.lean) concerns external calibration.
- [Rules](ZF/Rules.lean) and [Least](ZF/Least.lean) specify derivability for NF. The consistency sentence requires a closed database omitting falsity from the empty context. The joint theorem `ZF.end_to_end` also rules out internally finite refutations at every internal natural depth. [Endpoint](checks/Endpoint.lean) proves the implication for the concrete [NF calculus](Direct/Calculus.lean). The certificate proves existence of a finite derivation. It does not print the full first-order derivation tree.

## Proposition 8.7

[![Proposition 8.7](https://github.com/zaljohar/TTT/actions/workflows/prop87.yml/badge.svg?branch=zfc)](https://github.com/zaljohar/TTT/actions/workflows/prop87.yml?query=branch%3Azfc)

Explore [the two cardinality calculations](https://zaljohar.github.io/TTT/#prop87/overview) or [TTT on the exact carrier](https://zaljohar.github.io/TTT/#types/overview).

The [supplement](Prop87.lean) proves the exact cardinality $\beth_{\omega\cdot 2}$ of each type in the concrete construction before Transfer. See [the set-coded calculation](Prop87/Results.lean), [the Direct realization](Prop87/Direct.lean) and [the eleven target statements](Prop87/Verify.lean). This external cardinal calculation is separate from the internal ZFC derivation. The four-block bound on the construction data remains unchanged.

After fetching the cache below, run `bash Prop87/verify.sh` from this directory. The [workflow](../.github/workflows/prop87.yml) also checks the overlap with Direct. Its **TTT-Prop87-verification-report** artifact includes the regenerated proof, challenge exports, [seven semantic tests](Prop87/Semantic.lean), [dependency scan](Prop87/Audit.lean), logs and individual replay diagnostics. The five locks below apply with eleven separately specified targets. The [source controls](Prop87/Negative.sh) test ten invalid inferences. Other controls inject an unused axiom, change the target, present an admitted proof, forbid choice and replace the proof of `ZF.TypeCardinal.proposition_8_7` by the natural number zero. All six checkers must accept the original and reject the damaged export with the expected diagnostics. The same local sandbox option described below applies here.

## Reproduce

Use x86-64 Linux, the pinned Lean 4.36.0 distribution, Git, Python 3.10+, Bash, GNU coreutils and bubblewrap. Run from the repository root on the zfc branch.

```bash
cd zfc
lean --version
lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' Direct/*.lean ZF/*.lean | sort -u)
bash verify.sh
```

A quick theorem inspection after fetching the cache is `lake build ZF.EndToEnd && lake env lean -t 0 -j1 checks/Endpoint.lean`. For the complete run, the default Comparator requires working Linux namespaces. Only for trusted local inputs on a host without namespace support, `bash verify.sh --trusted-local` disables the Comparator sandbox and prints a warning. GitHub Actions disallows this option. Local logs are under `recheck.*`. Compilation and auxiliary audit programs run on the host in both modes.

Open the [ZFC workflow](https://github.com/zaljohar/TTT/actions/workflows/zfc.yml?query=branch%3Azfc) and select a run. Its **TTT-ZFC-verification-report** artifact contains the report, logs, manifests, and regenerated proof and formula exports when available. The report and upload steps also run on failure. Check the outcome in REPORT.md before using the evidence. The separate **TTT-verification-report** covers Direct.

## Verification scope

The five locks supplement the ordinary Lean kernel and a fresh replay of the imported environment.

| Lock | Required evidence |
|---|---|
| L1 | Pinned Mathlib, unchanged archive sources, regenerated export, and nine statements checked with Lake Comparator. The [challenge](checks/comparator/Challenge.lean.in) is built separately from lower-level definitions. Its target proofs are intentionally omitted and excluded from the solution. |
| L2 | Paranoid Lean accepts the export and rejects the corrupted proof. |
| L3 | Con-Leche in verified mode accepts and rejects respectively. |
| L4 | Con-Ron in verified mode accepts and rejects respectively. |
| L5 | NanoDa and Lean4Lean each accept and reject respectively. |

The [semantic checks](checks/Semantic.lean) use the actual theory and symbol definitions. [Whole](checks/Whole.lean) checks required dependencies and allowed axioms at trust level zero. It checks all safe ZF declarations and logs generated unsafe or partial implementations excluded as roots. Any such implementation reachable from a safe root fails the scan.

| Audit | Property checked |
|---|---|
| S1 | Pure ZFC has exactly the eight fixed axiom clauses and two pure schemata. |
| S2 | Changing auxiliary pair and constant interpretations preserves the theory and six named sentences. |
| S3 | The same carrier and edge table work for two arbitrary selections and lengths. |
| S4 | A single permutation supplies simultaneous images at all pairs of ranks. |
| S5 | The actual NF tuple satisfies the strict hereditary estimate. The least proof database lies in the fourth block and omits the contradiction. |
| S6 | Every internal natural depth has a unique safe level, preventing vacuous omission. |
| S7 | A refutation in the concrete NF calculus would produce a finite pure-ZFC refutation via the all-depths route. |

In addition, 52 named dependency tests distinguish the internal derivations from the external Direct proof and cardinal calibration. The export reader checks eight exact result types and the allowed Lean axioms `propext`, `Classical.choice` and `Quot.sound`. Seven expanded formulas are checked separately for closure and purity.

The adversarial suite tests ten invalid inferences, an unused local axiom, a changed conclusion, an admitted solution, a forbidden use of classical choice, and substitution of zero for the proof of `ZF.zfc_proves_con_nf`. The six negative replays require the same corrupted digest. Five require a type mismatch at the named theorem. NanoDa must fail its definitional equality assertion with exit 101. Lean4Lean can emit a pretty-printer panic on the malformed term. Only that negative invocation permits the fallback diagnostic, and the named mismatch remains required. These internal checks supplement mathematical review of the definitions.

## Source provenance

The source is TTT-NF-ZFC-Lean-Checked.zip with SHA-256 `f54f60648d3233b2589102a42a68f9a82358c15ba5d840c4444a0c0051bbe3d0`. [ARCHIVE.sha256](ARCHIVE.sha256) is the complete original manifest, including historical logs and background material omitted from this checkout. [SOURCE.sha256](SOURCE.sha256) covers the original proof, checks and build inputs. [GENERATED.sha256](GENERATED.sha256) pins the original seven formulas and the proof export regenerated by CI. [AUDIT.sha256](AUDIT.sha256) covers the added audit code and manifests. The original proof export has SHA-256 `1f0271c5482ff083a9d660dfd12372bd92534bf616232d03085fa3d757c8c19f`. The nine-statement challenge and seven Lean semantic tests were added for this branch.
