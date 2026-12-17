# Semantic audit repeated with Lean 4.36.0

**S1, S2, S3 and S7 all passed.** Both completed checks exited 0 without diagnostics. All 23 axiom reports match each other and those of the Lean 4.19.0 audit byte for byte. The reports list only subsets of `propext`, `Classical.choice` and `Quot.sound`.

The port uses Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib v4.36.0 (commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842). I compared the source of the joint theorem and the four files Syntax, Binders, Calculus and Finite with the original release. These five files were byte-identical. Other construction modules required porting.

The same checks as in the Lean 4.19 audit cover the following.

- A finite-context grammar for all selected positions, scoped binders, and a uniform translation preserving truth over arbitrary candidate interpretations.
- Extensionality and unique comprehension for arbitrary selections with parameters. The NF model predicate is equivalent on ℕ to satisfaction of the syntactic axioms for all integer-stratified formulas.
- A fixed family on copies of ℕ, its shift, and the erased relation. Examples include the 0, 2, 5, 7 selection, binder reuse, an impossible triangle, and countermodels failing extensionality or comprehension.
- Soundness applied at the zero valuation to derive consistency relative to the delivered natural-deduction calculus. A syntactic derivation of falsity from an added Russell instance tests the strength of that calculus.

The test file now uses `Fin.lt_def`, omits an unused simplification lemma, supplies the four-element functions explicitly in place of vector notation, and concludes the spaced selection test by definitional equality. The audited claims are unchanged.

## Reproduction and limits

From the project root run `lake env lean -t 0 checks/Spec.lean` after the build, or run `bash verify.sh` for the whole suite. The two earlier comparison outputs are in `records/semantic/`. See the main README for the process sandbox qualification.

These checks use the imported port's construction and soundness results. They test the semantic contract in two Lean versions. They do not independently reconstruct the whole proof, certify every manuscript step, prove completeness of an external calculus or establish consistency inside a formalization of ZFC. The fuller test design and limitations appear in the 4.19 semantic audit report.
