import Direct.RamseyRoute

/-!
# One common natural-number carrier

Transport the countable model and its shift along one bijection, then
erase types. Both the typed and untyped relations use ℕ as their external
domain. The bijection and the resulting membership relations are classical
existence witnesses. There is no assertion that membership is computable.
-/
namespace Direct
namespace Rebase

variable {M N : Type} {E : ℕ → ℕ → M → M → Prop} (e : N ≃ M)

def rel (E : ℕ → ℕ → M → M → Prop) (i j : ℕ) (x y : N) : Prop :=
  E i j (e x) (e y)

private theorem update (v : ℕ → N) (i : ℕ) (x : N) :
    e ∘ Function.update v i x = Function.update (e ∘ v) i (e x) := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [Function.update_of_ne h]

theorem truth (p : Form) (t : ℕ → ℕ) (v : ℕ → N) :
    p.eval (rel e E) t v ↔ p.eval E t (e ∘ v) := by
  induction p generalizing v with
  | bot | mem => exact Iff.rfl
  | eq i j => exact e.injective.eq_iff.symm
  | imp p q ih jh => exact imp_congr (ih v) (jh v)
  | ex i p ih =>
    simp only [Form.eval]
    constructor
    · rintro ⟨x,hx⟩
      rw [ih, update] at hx
      exact ⟨e x,hx⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := e.surjective y
      refine ⟨x,?_⟩
      rw [ih, update]
      exact hy

theorem transport (h : TTT E) : TTT (rel e E) where
  ext := by
    intro i j hij y z hyz
    apply e.injective
    apply h.ext i j hij
    intro a
    obtain ⟨x,rfl⟩ := e.surjective a
    exact hyz x
  comp := by
    intro s t hs v p hp i
    obtain ⟨y,hy⟩ := h.comp s t hs (e ∘ v) p hp i
    obtain ⟨z,rfl⟩ := e.surjective y
    refine ⟨z,fun x => ?_⟩
    rw [truth, update]
    exact hy (e x)

end Rebase

/-- A simultaneous realization on ℕ. The NF membership relation comes
from the very same tangled relation and its transported shift. -/
theorem nat_models :
    ∃ (E : ℕ → ℕ → ℕ → ℕ → Prop) (f : ℕ ≃ ℕ), TTT E ∧
      (∀ i j x y, E (i+1) (j+1) (f x) (f y) ↔ E i j x y) ∧
      NF (fun x y => E 0 1 x (f y)) ∧ DB.Model (fun x y => E 0 1 x (f y)) := by
  haveI := realRays.nonempty_vertices
  obtain ⟨M,hc,hi,F,g,ht,hg⟩ := shift_model realRays.tangled
  letI : Denumerable M := Classical.choice (nonempty_denumerable M)
  let e : ℕ ≃ M := (Denumerable.eqv M).symm
  let E := Rebase.rel e F
  let f := e.trans (g.trans e.symm)
  have tt : TTT E := Rebase.transport e ht
  have hf : ∀ i j x y, E (i+1) (j+1) (f x) (f y) ↔ E i j x y := by
    intro i j x y
    simp only [E, Rebase.rel, f, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact hg i j _ _
  have h := erase_types tt f hf
  exact ⟨E,f,tt,hf,h,h.deBruijn⟩

theorem nat_ttt : ∃ E : ℕ → ℕ → ℕ → ℕ → Prop, TTT E := by
  obtain ⟨E,_,ht,_⟩ := nat_models
  exact ⟨E,ht⟩

theorem nat_nf : ∃ R : ℕ → ℕ → Prop, NF R ∧ DB.Model R := by
  obtain ⟨E,f,_,_,hn,hd⟩ := nat_models
  exact ⟨fun x y => E 0 1 x (f y),hn,hd⟩

end Direct
