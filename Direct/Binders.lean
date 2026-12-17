import Direct.Syntax
import Mathlib.Data.Nat.Pairing

/-!
# Ordinary NF with local scope at every quantifier

A second, independent presentation of the language uses de Bruijn indices.
The type assigned to a bound variable is chosen locally. The semantics
below uses the untyped relation itself, without labels or any tier map.
The translation theorem proves that arbitrary nested binders, including
two binders assigned different types at the same nesting depth, are covered
by the first-order comprehension result of `Direct.Collapse`.
-/
namespace Direct

universe u

namespace DB

/-- A single-sorted formula. In the body of `ex`, index zero denotes the
bound variable. The previous variables receive indices one higher. -/
inductive Formula where
  | bot
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | imp (p q : Formula)
  | ex (p : Formula)

def push {A : Type*} (x : A) (v : ℕ → A) : ℕ → A
  | 0 => x
  | i+1 => v i

/-- Each existential may independently choose the type of its binder. -/
def Formula.Strat (t : ℕ → ℕ) : Formula → Prop
  | .bot => True
  | .eq i j => t i = t j
  | .mem i j => t j = t i + 1
  | .imp p q => p.Strat t ∧ q.Strat t
  | .ex p => ∃ k : ℕ, p.Strat (push k t)

variable {M : Type u}

/-- Ordinary first-order satisfaction with a single binary relation. -/
def Formula.holds (R : M → M → Prop) (v : ℕ → M) : Formula → Prop
  | .bot => False
  | .eq i j => v i = v j
  | .mem i j => R (v i) (v j)
  | .imp p q => p.holds R v → q.holds R v
  | .ex p => ∃ x, p.holds R (push x v)

/-- Full extensionality and the unbounded stratified comprehension scheme. -/
structure Model (R : M → M → Prop) : Prop where
  ext : ∀ y z, (∀ x, R x y ↔ R x z) → y = z
  comp : ∀ (v : ℕ → M) (p : Formula), (∃ t, p.Strat t) → ∀ (i : ℕ),
    ∃ y, ∀ x, R x y ↔ p.holds R (Function.update v i x)

/- A compiled variable name is a pair. Its second component gives the type.
The first component is odd for free names and even for bound names. -/
private def ty (j : ℕ) := (Nat.unpair j).2

private def fresh (d : ℕ) (ρ : ℕ → ℕ) : Prop :=
  ∀ i u k, d ≤ u → ρ i ≠ Nat.pair (2*u) k

private theorem translate (R : M → M → Prop) (p : Formula) {t : ℕ → ℕ}
    (hp : p.Strat t) (d : ℕ) (ρ : ℕ → ℕ) (hf : fresh d ρ)
    (ht : ∀ i, ty (ρ i) = t i) :
    ∃ q : Form, q.Strat ty ∧ ∀ (v w : ℕ → M),
      (∀ i, w (ρ i) = v i) → (q.holds R w ↔ p.holds R v) := by
  induction p generalizing t d ρ with
  | bot => exact ⟨.bot, trivial, fun _ _ _ => Iff.rfl⟩
  | eq i j =>
    refine ⟨.eq (ρ i) (ρ j), ?_, fun v w hv => ?_⟩
    · exact (ht i).trans (Eq.trans hp (ht j).symm)
    · change w (ρ i) = w (ρ j) ↔ v i = v j
      rw [hv, hv]
  | mem i j =>
    refine ⟨.mem (ρ i) (ρ j), ?_, fun v w hv => ?_⟩
    · change ty (ρ j) = ty (ρ i) + 1
      rw [ht, ht]; exact hp
    · change R (w (ρ i)) (w (ρ j)) ↔ R (v i) (v j)
      rw [hv, hv]
  | imp p q ih jh =>
    change p.Strat t ∧ q.Strat t at hp
    obtain ⟨a,ha,ea⟩ := ih hp.1 d ρ hf ht
    obtain ⟨b,hb,eb⟩ := jh hp.2 d ρ hf ht
    refine ⟨.imp a b, And.intro ha hb, fun v w hv => ?_⟩
    exact imp_congr (ea v w hv) (eb v w hv)
  | ex p ih =>
    obtain ⟨k,hk⟩ := hp
    let j := Nat.pair (2*d) k
    have hf' : fresh (d+1) (push j ρ) := by
      intro i u m hu
      cases i with
      | zero =>
        intro he
        have e := (Nat.pair_eq_pair.mp (show Nat.pair (2*d) k = Nat.pair (2*u) m from he)).1
        omega
      | succ i => exact hf i u m (by omega)
    have ht' : ∀ i, ty (push j ρ i) = push k t i := by
      rintro (_|i)
      · simp [push, ty, j, Nat.unpair_pair]
      · exact ht i
    obtain ⟨q,hq,eq⟩ := ih hk (d+1) _ hf' ht'
    refine ⟨.ex j q, hq, fun v w hv => ?_⟩
    change (∃ x, q.holds R (Function.update w j x)) ↔
      ∃ x, p.holds R (push x v)
    apply exists_congr
    intro x
    apply eq
    rintro (_|i)
    · exact Function.update_self _ _ _
    · exact (Function.update_of_ne (hf i d k le_rfl) x w).trans (hv i)

/-- The syntax used in the reduction admits every locally stratified formula.
The equivalence holds uniformly as the comprehension variable is varied. -/
theorem to_named (R : M → M → Prop) (p : Formula)
    {t : ℕ → ℕ} (hp : p.Strat t) (v : ℕ → M) (i : ℕ) :
    ∃ (q : Form) (s : ℕ → ℕ) (w : ℕ → M) (j : ℕ), q.Strat s ∧
      ∀ x, q.holds R (Function.update w j x) ↔ p.holds R (Function.update v i x) := by
  let ρ := fun n => Nat.pair (2*n+1) (t n)
  have hf : fresh 0 ρ := by
    intro n u k _ h
    have := (Nat.pair_eq_pair.mp h).1
    omega
  have ht : ∀ n, ty (ρ n) = t n := by
    intro n; simp [ty, ρ, Nat.unpair_pair]
  obtain ⟨q,hq,eq⟩ := translate R p hp 0 ρ hf ht
  let w := fun j => v ((Nat.unpair j).1 / 2)
  refine ⟨q, ty, w, ρ i, hq, fun x => eq _ _ ?_⟩
  intro j
  by_cases hij : j = i
  · subst j; simp
  have hn : ρ j ≠ ρ i := by
    intro h
    have := (Nat.pair_eq_pair.mp h).1
    omega
  rw [Function.update_of_ne hn, Function.update_of_ne hij]
  simp only [w, ρ, Nat.unpair_pair]
  exact congrArg v (by omega)

end DB

theorem NF.deBruijn {M : Type u} {R : M → M → Prop} (h : NF R) : DB.Model R where
  ext := h.ext
  comp := by
    rintro v p ⟨t,ht⟩ i
    obtain ⟨q,s,w,j,hq,e⟩ := DB.to_named R p ht v i
    obtain ⟨y,hy⟩ := h.comp w q ⟨s,hq⟩ j
    exact ⟨y, fun x => (hy x).trans (e x)⟩

end Direct
