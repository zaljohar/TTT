import ZF.Construction
import ZF.EachBound
import Direct

/-!
Precise connection to the already checked external proof. Only the present
file imports the external consistency theorem. No theorem below turns the
metatheory's natural numbers into all natural numbers of an arbitrary model.
-/
namespace ZF.Code
open ZF.Code.Finite

theorem checked_external : ¬ Direct.DB.Derives [] .bot := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := Direct.end_to_end
  exact h

/-- For every external cutoff there is an ordinary first-order ZFC proof
ruling out certificates whose pair trees have at most this depth. -/
theorem zfc_each_bound (n : Nat) : Proves PureZFC (purify (noShortTrace n)) :=
  each_bound checked_external n

theorem standard_trees {M : Type} {s : Str M} (h : Models s) (hs : StandardHF s) :
    ConNF s :=
  (standard_adequacy h hs).mpr checked_external

/-- The gap is a precise statement about nonstandard certificates.
This equivalence does not assert either side. -/
theorem remaining_iff : Goal ↔ NoNonstandardTrace :=
  (pure_iff conSentence.form).trans (nonstandard_gap checked_external)

/-- If the target failed, a structure and a candidate certificate would
exist outside every externally fixed depth. The quantifier over depth is
in the metatheory. -/
theorem obstruction (hn : ¬ Goal) :
    ∃ (M : Type) (s : Str M), Models s ∧ ∃ H u, Domain s H ∧ s.mem u H ∧
      (∀ n, ¬ Depth s n u) ∧ (∀ b, Guard s u b → s.mem (bad s) b) := by
  by_contra h
  apply hn
  apply remaining_iff.mpr
  intro M s hm H hh u hu ng guard
  exact h ⟨M,s,hm,H,u,hh,hu,fun n hd => ng (generated_iff_depth.mpr ⟨n,hd⟩),guard⟩

end ZF.Code
