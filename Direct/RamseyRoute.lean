import Direct.BackForth
import Direct.Hull
import Direct.Saturation
import Direct.Assembly
import Direct.Rays
import Direct.Calculus
import Direct.Infinity

/-!
# The Ramsey and back-and-forth route to NF
This file does not import the direct cylinder quotient. Compactness is
implemented by an ultraproduct indexed by finite sets of tests. Instead
of taking a new elementary extension for each individual witness, one
countably saturated ultrapower provides all the required witnesses.
-/
namespace Direct

/-- Shift on a countable model. The partial maps extend inside a
countable hull closed under both directions of witness selection. -/
theorem shift_model {M : Type} [Nonempty M] {E : ℕ → ℕ → M → M → Prop} (h : TTT E) :
    ∃ N : Type, Countable N ∧ Infinite N ∧
      ∃ (F : ℕ → ℕ → N → N → Prop) (f : N ≃ N), TTT F ∧
        ∀ i j x y, F (i+1) (j+1) (f x) (f y) ↔ F i j x y := by
  obtain ⟨A,ha,R,tr,ar⟩ := Compact.ambiguity h
  obtain ⟨B,hb,U,tu,au,sat⟩ := saturatedModel tr ar
  obtain ⟨S,hc,ne,cl,ts⟩ := countable_hull tu (BackForth.close sat)
  haveI : Nonempty S := ne.to_subtype
  obtain ⟨f,hf⟩ := BackForth.isomorphism (S := S) (sat := sat) au cl hc ne
  exact ⟨S,hc,ts.infinite,(fun i j (x y : S) => U i j x.val y.val),f,ts,hf⟩

/-- Countable full NF, with the original type-erasure argument. -/
theorem ramsey_nf :
    ∃ N : Type, Countable N ∧ Infinite N ∧ ∃ R : N → N → Prop, NF R ∧ DB.Model R := by
  haveI := realRays.nonempty_vertices
  obtain ⟨N,ct,inf,F,f,ht,hf⟩ := shift_model realRays.tangled
  have h := erase_types ht f hf
  exact ⟨N, ct, inf, _, h, h.deBruijn⟩

theorem ramsey_consistent : ¬ DB.Derives [] .bot := by
  obtain ⟨N, _, inf, R, _, model⟩ := ramsey_nf
  exact model.consistent
end Direct
