# Tangled type theory and NF · Lean verification report

**17 December 2026 · Audited release for Lean 4.36.0**

The ordinary Lean kernel, all five technical locks, all seven internal semantic audits and the adversarial suite described below passed on the audited release. **Process isolation remains unverified.** This host blocked bubblewrap's loopback setup. Lake Comparator therefore ran with its sandbox disabled on locally generated exports. Its warning is retained in the logs. Each of the six checker executables was also run directly on the same proof.

## What Lean proved

In `Direct.lean`, `Direct.end_to_end` produces one family of relations E on copies of ℕ and one bijection f. This family satisfies TTT, every increasing finite restriction for every finite type bound, and the shift law. The single erased relation

$$
R(x,y) \longleftrightarrow E(0,1,x,f(y))
$$

satisfies the named and de Bruijn presentations of NF. The final conjunct is `¬ Direct.DB.Derives [] Direct.DB.Formula.bot`. It excludes an empty-context proof of falsity in the supplied classical NF calculus. The metatheory is Lean with `propext`, `Classical.choice` and `Quot.sound`. An internal formalization of ZFC and an arithmetized ZFC-to-NF consistency implication are outside this result.

The earlier target TTT⁴[8] appears as `Direct.ttt4_eight`. The proof of `Direct.ttt4_exists` quantifies over every natural n. The four-position bound includes the output. In a chosen sequence, membership links successive positions. For example, 0, 2, 5, 7 permits links 0→2, 2→5 and 5→7. The same links are reused in other selections. The scheme excludes a single formula simultaneously using all three sides of a membership triangle.

## Five locks and the baseline kernel

| Check | Result | Evidence |
| --- | --- | --- |
| Ordinary Lean | Pass | All 44 proof modules built. The default kernel also accepted the full export. |
| L1 · Frozen statements and Mathlib | Pass, local mode | Lake Comparator matched 27 targets against a separately built challenge from the issued archive. The configuration permits no definition holes. The proof export reproduced byte for byte. |
| L2 · leanchecker-paranoid | Pass | The bundled paranoid executable accepted the complete export and rejected the altered proof term. |
| L3 · con-leche | Pass | Verified mode accepted 12,165 declaration records and diagnosed the corrupted final theorem. |
| L4 · con-ron | Pass | Verified mode independently accepted the same 12,165 records and diagnosed the corrupted final theorem. |
| L5 · NanoDa and Lean4Lean | Both passed | NanoDa checked 13,137 expanded declarations. Lean4Lean reported 12,166 after grouping primitives. Both refused the corrupted input. |

All checker counts refer to the same export. Constructors, recursors and quotient primitives account for the different totals. The environment comparison matched 13,137 declaration types and 11,730 bodies. It covered all 1,498 safe local declaration entries, representing 1,481 distinct names. The 17 repeated occurrences agreed in type and value. The three allowed axioms were the only axioms in the proof export. Neither an admitted proof nor a project-specific axiom was found.

## Seven semantic audits

| Audit | Result | What was checked |
| --- | --- | --- |
| S1 · Language fidelity | Pass | A second finite-context grammar translates into the named syntax with proof of truth preservation for arbitrary relations and valuations. Binder reuse and stratification were tested. |
| S2 · Axiom fidelity | Pass | Extensionality, unique comprehension with parameters, the witness scope, and the formula-valued NF axioms were checked. Natural and integer stratifiability agree. |
| S3 · Full scheme coverage | Pass | The alternative specification holds for every strictly increasing finite selection, with arbitrary gaps and formula depth. The finite examples supplement a quantified Lean result. |
| S4 · Same-model integrity | Pass | The family is chosen before the selections. Tests reuse a comprehension witness across overlapping selections and check one shift in the erased relation. The raw graph and the countable shifted model are distinct stages. |
| S5 · Induction and recursion | Pass | Reviewed graph stages, supports, locality, preceding-rank orbit counts, exact stabilizers, gap restoration, and the reductions. Restoration decreases the finite omission count. |
| S6 · Dependencies and axioms | Pass | Traversal from all safe local roots visited 12,809 names. Seven dependency tests checked required intermediate theorems and excluded shortcuts, including NF assumptions in the direct TTT construction. |
| S7 · Syntactic consistency | Pass | The audit obtained consistency again by applying soundness to the actual model at the zero valuation. A separate syntactic derivation produces falsity from an added Russell comprehension instance. |

Six Lean audit files produced 47 axiom reports. The supporting reviews appear in `docs/Language-and-NF.md`, `docs/Language-and-NF-436.md`, `docs/Graph.md` and `docs/Checks.md`. These are internal, AI-assisted audits. Some reviewers also contributed to the implementation. Independent mathematical peer review remains separate.

## Adversarial results

| Deliberate fault or boundary case | Observed result |
| --- | --- |
| Replace the final consistency conjunct by True | Comparator rejected the changed statement of `Direct.end_to_end`. |
| Submit the challenge's admitted proofs as a solution | Comparator rejected `sorryAx`. Only the challenge and altered comparison data contain intentionally omitted proofs. |
| Keep the theorem statement and replace its proof by the natural number zero | All six executables rejected it. Five reported a type mismatch naming the theorem. NanoDa failed its definitional-equality assertion with status 101. |
| Remove choice from the permitted axioms | NanoDa identified `Classical.choice` as forbidden. |
| Try an empty carrier, false relation, identity relation, unstratified diagonal or mixed triangle | The bare TTT predicate can hold vacuously on an empty type. The actual witnesses are infinite or explicitly on ℕ. The other controls exposed the expected axiom or typing failures. |
| Reverse a displacement, shrink supports, use the wrong rank or shift, or change a shared coordinate | Lean proved the relevant obstructions, including failure of the lower-rank matching and a changed erased link under the wrong shift. |
| Interchange infinitely many almost-everywhere statements with one simultaneous statement | Lean proved the distinction and checked witnesses for finite-coordinate predicates. Both reductions to NF were examined. |
| Stress the profile and restoration arithmetic | All 65,535 nonempty selections through label 15 passed, including 16,383 nontrivial restorations and 8,178 shared endpoints. All five intentionally defective rules were detected. The extra tests covered 412 long or irregular selections and 1,024 successive shared-gap deletions. |

The Python tests concern finite index arithmetic. The existence claims come from Lean. The auxiliary finite predicate retains pairwise extensionality even for bounds zero and one. This strengthening has no effect on the four-position case.

## Corrections and remaining qualifications

- The original Lean 4.19 export reached an unsupported implementation of `Nat.ble` in both verified checkers. I moved the project to Lean 4.36.0 and matching Mathlib. I adapted five modules for library names, rewriting and a minimal-support argument. The other 39 proof modules, including the joint theorem, are byte-identical. The supplied patch reproduces all 44 modules from the archived original. Neither checker was modified. The five-lock verdict applies to this 4.36 release.
- The first integrated negative test aborted while Lean4Lean formatted the deliberate mismatch. The corrected runner uses its fallback printer on that malformed input and requires an explicit type mismatch at the named theorem. The genuine proof retains abort-on-panic. The initial diagnostic is preserved under `records/harness/`. The build also emits nonfatal migration and style warnings.
- Bubblewrap could not create a `NETLINK_ROUTE` socket. The recorded run used `bash verify.sh --trusted-local`. The default `bash verify.sh` requests sandboxing on a compatible host. The local results rely on trusted build and export tools. They provide no security certification against a malicious build environment.
- The comparison baseline was extracted from the issued formalization. The separate semantic review addresses its mathematical interpretation. These tests cover the listed attacks and provide no exhaustive guarantee against every possible specification error.

## Reproduction and identifiers

Start with the archive's README. The primary logs are `records/rebuild/console.log`, `records/rebuild/combined.log`, `records/acceptance.log`, `records/rejection.log` and `records/reconstruction.log`. The inputs and complete package contents have separate checksum manifests.

| Item | Identifier |
| --- | --- |
| Lean 4.36.0 | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib v4.36.0 | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Original 4.19 archive SHA-256 | `4ab8b4c7aedc0afe2a6e5e73b88738a1c341105f64b7b2e0bb73922398370c49` |
| Frozen challenge SHA-256 | `112c87dabe0cb081f0a5a7d7b7ee4128701e53ac65cac531c6599dd4598387a7` |
| Full proof export SHA-256 | `7eeee39d570b6d5fab2b10269cc6f0f9010c9843d08122931c225f0ad2353998` |
