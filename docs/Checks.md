# Reading the verification record

The original 4.19 archive is in `frozen/`. The proof and the two comparison files were generated separately. The source baseline is the issued mathematical statement as formalized in that archive. It was fixed before the compatibility work. The semantic review checks the relation between those definitions and the research question.

## Three different inventories

1. `Replay.lean` walks the module tables. It compares repeated names against the environment and follows the used constants in each declaration. This reaches 12,809 names. The seven named dependency tests require particular intermediate results and forbid particular shortcuts. The axiom check is separate from the printed `#print axioms` reports.
2. `checks/Export36.lean` starts with every safe, nonpartial project declaration plus Lake's required primitive roots. It calls the bundled exporter. `checks/Audit36.lean` reparses that file and compares all exported names, kinds, level parameters, types and ordinary values with the compiled Lean environment after the exporter's metadata normalization. It also compares recursor rules. The resulting inventory has 13,137 expanded constants, including 11,730 bodies. The two inventories have different root sets and traversal rules.
3. `provenance/counts.py` counts 12,169 top-level objects in the solution. The 432 inductive entries include 534 constructors and 434 recursors. Expanding these gives 13,137 entries. Grouping four quotient entries as one gives the 12,166 count reported by Lean4Lean. Excluding all four from the top-level count gives the 12,165 reported by con-leche and con-ron. Each verified checker also records how it handles the nested Lean.Syntax block. All six read the same solution file.

## Two routes to the consistency statement

The dependency checks require the graph, locality, exact stabilizer, matching, bridge, windows and comprehension results in the TTT proof. They exclude the formal NF model, NF consistency, the Ramsey reduction and the finite-coordinate reduction from the direct TTT existence argument. The joint result follows the Ramsey, saturation, countable hull and back-and-forth route. A separate proof uses the finite-coordinate ultrafilter quotient. Both depend on the common graph argument and the soundness theorem.

The six `checks/Reductions.lean` tests address possible confusion between these routes. They distinguish almost-everywhere growth for each fixed pair from simultaneous growth on the whole integer line, prove the finite-coordinate witness property, derive both model conclusions under the stated nonempty TTT hypothesis, prove uniqueness of the shift for a fixed erased relation, exhibit a changed link after a wrong shift, and specialize ordered labels to the integers. These statements use proved intermediate theorems. They supply no external axioms.

## Trust and recorded diagnostics

The source rebuild and the checkers were run locally. The build logs include deprecation, module-system and tactic-style warnings. The positive checks must finish successfully. Errors and assertion failures in deliberately failing tests are recorded separately. The first integrated run set Lean's abort-on-panic variable for all subprocesses. For a deliberately ill-typed term Lean4Lean hit a pretty-printer issue and aborted before printing the mismatch. The runner flagged this as a failure. The revised runner retains abort-on-panic for the real proof and restores Lean4Lean's default fallback printer for that single malformed input. It requires the named theorem and the explicit type mismatch. NanoDa's corresponding rejection must be its specific definitional-equality assertion with status 101.

The checksums bind the supplied files together. They are not a signature by an external verifier. Build dependencies and the checker toolchain must come from trusted sources. The sandbox test in `records/sandbox-test.log` was a separate minimal control to identify the environment limitation.
