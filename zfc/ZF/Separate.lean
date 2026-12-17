import ZF.Quote
import ZF.Theory

/-!
Use a first-order certificate to instantiate the actual ZFC schemes.
An arbitrary external predicate may not be used without its certificate.
-/
namespace ZF
open Function

variable {M : Type} {s : Str M} (h : Models s) {n : Nat}
  {P : {X : Type} → Str X → (Nat → X) → Prop}

include h

theorem separate (q : Relation n P) (A : M) (v : Nat → M) :
    ∃ B, ∀ x, s.mem x B ↔ s.mem x A ∧ P s (update v 0 x) := by
  obtain ⟨B,hB⟩ := h.sep A q.form v
  exact ⟨B,fun x => (hB x).trans (and_congr_right fun _ => q.correct s _)⟩

theorem replaceImage (q : Relation n P) (A : M) (v : Nat → M)
    (hu : ∀ x, s.mem x A → ∃! y, P s (update (update v 0 x) 1 y)) :
    ∃ B, ∀ y, s.mem y B ↔ ∃ x, s.mem x A ∧ P s (update (update v 0 x) 1 y) := by
  have hu' : ∀ x, s.mem x A → ∃! y, q.form.eval s (update (update v 0 x) 1 y) := by
    intro x hx
    obtain ⟨y,h₁,h₂⟩ := hu x hx
    exact ⟨y,(q.correct s _).mpr h₁,fun z hz => h₂ z ((q.correct s _).mp hz)⟩
  obtain ⟨B,hB⟩ := h.repl A q.form v hu'
  exact ⟨B,fun y => (hB y).trans (exists_congr fun x => and_congr_right fun _ => q.correct s _)⟩

end ZF
