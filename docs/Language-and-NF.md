# Semantic audit of the delivered TTT and NF endpoints

**Result.** S1, S2, S3 and S7 passed the tests below. I found no substantive mismatch between the target schemes on pages 1 and 13 of TTT-Direct-Omega.pdf and the statements checked here. The central test is a quantified theorem about all finite selections and all formulas of a second syntax. The worked examples are additional checks.

The test file is `Spec.lean`, in namespace `Contract`. It imports `Direct` without editing the delivered project. I compared `Direct.lean`, `Direct/Syntax.lean`, `Direct/Finite.lean`, `Direct/Binders.lean` and `Direct/Calculus.lean` with the manuscript. I checked the tests with Lean 4.19.0, commit 6caaee842e94, on the built delivery. All 23 axiom reports in `run.log` use subsets of `propext`, `Classical.choice` and `Quot.sound`. No warnings or errors were printed. The command returned exit status 0.

## Files

This design review was first run against the original Lean 4.19 release. Its test source and output are in `records/original-4.19/`. The ported test is `checks/Spec.lean` and its current results are in `records/rebuild/Spec.log`. Run `bash verify.sh` from the audited project root to reproduce the current checks.

## S1. Language and interpretation

I used a second grammar, `Wff m t`, with a finite context of `k` variables typed by positions in `Fin m`. Equality requires evidence of identical positions. Membership requires evidence that the right position is exactly one higher than the left. Negation, conjunction and universal quantification are primitive. In standard classical first-order logic these express the other connectives and existential quantification. The paper's sequence indexed from 0 through m has m + 1 positions. In this audit the parameter m itself counts the positions.

A binder adds a new slot at the front of the context. The interpretation `Wff.truth` quantifies over all natural numbers in the appropriate copy and leaves existing slots intact. It uses a separate input relation for each pair of positions. The infinitely many labels have externally equal carriers. The type discipline forbids testing cross-sort identity or using a nonadjacent link in a given selection.

`independent_compile` proves by induction that every such formula is equivalent to a stratified named formula in the delivered language. The equivalence holds for **every** candidate relation family and assignment, with no model assumption. The encoding pairs a reverse slot index with the type position. The lemmas `name_inj`, `tag_name` and `bind_env` check the absence of collisions, the type and the binder update respectively. This proof uses neither the project's de Bruijn compiler nor its translation theorem. A single type assignment for named variables therefore loses no instance through shadowing or type reuse.

## S2. Axioms

`Spec A` explicitly requires extensionality on each adjacent selected link and a unique element of the next sort representing each defining formula, for each valuation of a finite context. Only the distinguished slot is changed when the element variable varies. The set witness is introduced outside the formula and its valuation. Other parameters may have any selected sort, including the output sort. Uniqueness follows from extensionality.

`bridge` proves the implication from the delivered finite scheme to this specification. `flat` also proves the specification when every relation symbol is interpreted by the same NF relation. For the untyped syntax, `ext_iff` and `comp_iff` check both directions of the meanings of the actual formula-valued axioms on **arbitrary** relations on ℕ. In particular, for any formula p, even an unstratified one, the comprehension sentence at index i reads as existence of a y such that for every x, membership of x in y is equivalent to truth of p under the original valuation updated only at i. This last check tests the two-index shift of parameters past y and x. It does not assert that unstratified sentences hold.

`nf_iff` proves equivalence on ℕ between the delivered de Bruijn model predicate and satisfaction of the two syntactic schemes under every parameter assignment, using integer stratifications. `strat_iff_signed` checks equivalence of natural and integer stratifiability. The lower bound for the shift is formula-dependent. Unused variables may have types unbounded below.

One harmless strengthening occurs for the auxiliary finite bound d = 0 or 1. The delivered finite predicate requires extensionality for every increasing pair even when a selection of size at most d cannot contain a pair. This causes no difference for d = 4 or for the full scheme. In `Spec`, windows with fewer than two positions have no link obligations.

## S3. Coverage and adverse examples

`audited` derives from the delivered joint theorem one family E on copies of ℕ, one bijection f shifting its labels, the independent specification for **every** strictly increasing finite selection from ℕ, and the erased specification for all finite type bounds using the single relation R(x,y) = E(0,1,x,f(y)). E is chosen before the selection. Every occurrence of a link in different selections therefore uses the same E. Neither formula depth, number of parameters, nor label gaps are bounded. Every restriction to at most four positions, including the output, follows immediately.

| Test | Checked outcome |
| --- | --- |
| `spaced` | For the actual labels 0, 2, 5, 7 the defining formula uses E₀₂(a,x), E₂₅(x,c) and the negation of ∀z E₅₇(c,z). The unique output y is represented via E₂₅(x,y). |
| `mixed_ok` | Sibling bound variables at index zero can be typed below and above the same free parameter in one formula. Its comprehension axiom is formally derivable. |
| `no_triangle` | No single stratification permits the links 0→1, 1→2 and 0→2 between the same three variables in one formula. |
| `no_flat_window` | An everywhere-false relation on ℕ fails extensionality. |
| `eq_fails` | Identity on ℕ satisfies extensionality but fails the independent comprehension test for a universal set. |
| `no_diagonal`, `diagonal_possible` | The Russell predicate is unstratifiable. At the same time any NF model on ℕ has a self-member, since it has a universal set. The stratification guard restricts the comprehension scheme. |

## S7. The consistency bridge

I examined each constructor of `Direct.DB.Derives` and the corresponding case of `Derives.sound`. Hypotheses, weakening, substitution and cut operate on finite lists. Implication, classical reductio and absurdity are present. Existential introduction instantiates a free index and elimination raises the conclusion and all old hypotheses under the fresh binder. Equality has reflexivity and replacement in any formula. The two theory constructors assert the actual formula schemes. There is no semantic premise in the derivability definition.

The tests derive the following facts in Lean.

- `allI` and `allE` give universal quantifier rules with the expected raised context for introduction. `leibniz_under_binder` exercises variable replacement inside a quantifier.
- `of_signed` turns every integer-stratified formula into a derivation of its comprehension sentence.
- `refute_bad_scheme` produces a purely syntactic deduction of falsity from a single added Russell comprehension sentence. It uses existential elimination, universal instantiation, and propositional reasoning. A spurious unrestricted scheme would therefore break consistency in this actual calculus.
- `audited` rederives the absence of a proof of falsity from no hypotheses by applying the delivered soundness theorem at the constant zero valuation. It ignores the final consistency conjunct of `Direct.end_to_end` and does not call `Model.consistent`. `rejects_bad_scheme` then rules out an empty-context derivation of the Russell sentence by cut. `no_collapse` also rules out a derivation identifying arbitrary free variables.

## Limits of this audit

The new semantics and compiler establish coverage by a sufficient implication for TTT. There is no formal parser for the manuscript and no theorem identifying every possible encoding of first-order syntax. The NF biconditional uses the delivered de Bruijn grammar and its satisfaction function. The review uses the existing soundness and model-construction proofs. A contributor to the proof project conducted these tests. External peer review remains separate. It does not certify all intermediate mathematical claims of the paper or the fidelity of each construction step.

The consistency statement is external to the object theory and concerns the specified classical natural-deduction calculus. This file neither proves completeness for that calculus nor translates a second external proof system into it. Lean's metatheory with its stated axioms is the setting for these results. No internal proof over a formalized axiom system of ZFC, arithmetized consistency statement, or executable membership decision procedure is supplied by this audit.
