import Direct.Syntax
import Mathlib.Data.Fintype.Card

/-!
# Nonempty models have infinite external carriers

In each case comprehension represents the empty subset and each singleton.
The resulting singleton map is injective and misses the empty object.
These statements are about cardinality in the metatheory.
-/

namespace Direct
universe u
variable {M : Type u}

private theorem infinite_of_singles (R : M → M → Prop)
    (empty : ∃ y, ∀ x, R x y ↔ False)
    (single : ∀ a, ∃ y, ∀ x, R x y ↔ x = a) : Infinite M := by
  obtain ⟨z,hz⟩ := empty
  let f := fun a => Classical.choose (single a)
  have hf (a x : M) : R x (f a) ↔ x = a := Classical.choose_spec (single a) x
  have hmem (a : M) := (hf a a).mpr rfl
  have hinj : Function.Injective f := by
    intro a b he
    exact (hf b a).mp (he ▸ hmem a)
  refine Infinite.mk (fun hfin => ?_)
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hinj z
  exact (hz a).mp (ha ▸ hmem a)

variable [Nonempty M]

theorem NF.infinite {R : M → M → Prop} (h : NF R) : Infinite M := by
  obtain ⟨a⟩ := ‹Nonempty M›
  refine infinite_of_singles R (h.comp (fun _ => a) .bot ⟨fun _ => 0, trivial⟩ 0) ?_
  intro y
  obtain ⟨z,hz⟩ := h.comp (fun _ => y) (.eq 0 1) ⟨fun _ => 0, rfl⟩ 0
  refine ⟨z,fun x => ?_⟩
  simpa [Form.holds, Form.eval] using hz x

theorem TTT.infinite {E : ℕ → ℕ → M → M → Prop} (h : TTT E) : Infinite M := by
  obtain ⟨a⟩ := ‹Nonempty M›
  refine infinite_of_singles (E 0 1)
    (h.comp id (fun _ => 0) strictMono_id (fun _ => a) .bot trivial 0) ?_
  intro y
  obtain ⟨z,hz⟩ := h.comp id (fun _ => 0) strictMono_id (fun _ => y) (.eq 0 1) rfl 0
  refine ⟨z,fun x => ?_⟩
  simpa [Form.eval] using hz x

end Direct
