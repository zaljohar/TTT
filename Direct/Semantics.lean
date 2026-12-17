import Direct.Chains

/-!
# From finite supported windows to the entire first-order scheme

Only the finitely many variable names used by the formula need supports.
A separate permutation acts at each type. The variable-name bound in
`Form.invariance` is retained through both directions of existential transfer.
-/
namespace Direct

variable {G W : Type} [Group G] [MulAction G W]

/-- A strict upper bound on all variable names occurring in atoms. -/
def Form.arity : Form → ℕ
  | .bot => 0
  | .eq i j | .mem i j => max i j + 1
  | .imp p q => max p.arity q.arity
  | .ex _ p => p.arity

/-- A strict upper bound on the lower positions of all membership atoms. -/
def Form.edges (t : ℕ → ℕ) : Form → ℕ
  | .bot | .eq _ _ => 0
  | .mem i _ => t i + 1
  | .imp p q => max (p.edges t) (q.edges t)
  | .ex _ p => p.edges t

theorem Form.invariance {E : ℕ → ℕ → W → W → Prop} {s t : ℕ → ℕ}
    {n : ℕ} {σ : ℕ → Equiv.Perm W}
    (hσ : ∀ j < n, ∀ x y,
      E (s j) (s (j+1)) (σ j x) (σ (j+1) y) ↔ E (s j) (s (j+1)) x y)
    (p : Form) (hp : p.Strat t) (hn : p.edges t ≤ n)
    {v w : ℕ → W} (hw : ∀ j < p.arity, σ (t j) (v j) = w j) :
    p.eval E (s ∘ t) w ↔ p.eval E (s ∘ t) v := by
  induction p generalizing v w with
  | bot => exact Iff.rfl
  | eq i j =>
    change t i = t j at hp
    change w i = w j ↔ v i = v j
    simp only [arity] at hw
    rw [← hw i (by omega), ← hw j (by omega), hp]
    exact (σ (t j)).injective.eq_iff
  | mem i j =>
    change t j = t i + 1 at hp
    simp only [arity] at hw
    simp only [edges] at hn
    simp only [eval, Function.comp_apply]
    rw [← hw i (by omega), ← hw j (by omega), hp]
    exact hσ _ hn _ _
  | imp p q ih jh =>
    change p.Strat t ∧ q.Strat t at hp
    simp only [edges, max_le_iff] at hn
    simp only [arity] at hw
    exact imp_congr (ih hp.1 hn.1 (fun j hj => hw j (by omega)))
      (jh hp.2 hn.2 (fun j hj => hw j (by omega)))
  | ex i p ih =>
    have aux : ∀ x, p.eval E (s ∘ t) (Function.update w i (σ (t i) x)) ↔
        p.eval E (s ∘ t) (Function.update v i x) := by
      intro x
      apply ih hp hn
      intro j hj
      by_cases hji : j = i
      · subst j; simp
      · simp only [Function.update_of_ne hji]; exact hw j hj
    simp only [eval]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x,rfl⟩ := (σ (t i)).surjective y
      exact ⟨x, (aux x).mp hy⟩
    · rintro ⟨x, hx⟩
      exact ⟨_, (aux x).mpr hx⟩

theorem Chain.finite_params (C : Chain G W) (k : ℕ) (θ : ℕ → Equiv.Perm W)
    (t : ℕ → ℕ) (v : ℕ → W) (m : ℕ) :
    ∃ F : Set W, F.Finite ∧ ∀ g : G, (∀ w ∈ F, g • w = w) →
      ∀ j < m, C.act (k + t j) g ((θ (t j)).symm (v j)) = (θ (t j)).symm (v j) := by
  induction m with
  | zero => exact ⟨∅, Set.finite_empty, fun _ _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ m ih =>
    obtain ⟨F,hF,hf⟩ := ih
    obtain ⟨A,hA,ha⟩ := C.supp (k+t m) ((θ (t m)).symm (v m))
    refine ⟨F ∪ A, hF.union hA, fun g hg j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact hf g (fun w hw => hg w (Or.inl hw)) j h
    · exact ha g (fun w hw => hg w (Or.inr hw))

/-- All selections respect extensionality and comprehension, including
formulas with multiple bound variables of arbitrary types. -/
theorem Windows.ttt {E : ℕ → ℕ → W → W → Prop} (h : Windows G E) : TTT E := by
  constructor
  · intro i j hij y z hyz
    let s : ℕ → ℕ := fun n => match n with
      | 0 => i
      | n+1 => j+n
    have hs : StrictMono s := by
      apply strictMono_nat_of_lt_succ
      intro n
      cases n with
      | zero => exact hij
      | succ n => exact Nat.lt_succ_self _
    obtain ⟨C,k,θ,hθ⟩ := h s hs 1
    apply (θ 1).symm.injective
    apply C.ext (k+0)
    intro x
    have h₁ := hθ 0 (by decide) x ((θ 1).symm y)
    have h₂ := hθ 0 (by decide) x ((θ 1).symm z)
    rw [← h₁, ← h₂]
    simpa [s] using hyz (θ 0 x)
  · intro s t hs v p hp i
    let n := max (p.edges t) (t i + 1)
    obtain ⟨C,k,θ,hθ⟩ := h s hs n
    let P := fun x => p.eval E (s ∘ t) (Function.update v i (θ (t i) x))
    obtain ⟨F,hF,hf⟩ := C.finite_params k θ t v p.arity
    have hinv : ∀ g : G, (∀ w ∈ F, g • w = w) → ∀ x,
        P (C.act (k+t i) g x) ↔ P x := by
      intro g hg x
      let σ : ℕ → Equiv.Perm W := fun j =>
        (θ j).symm.trans ((C.act (k+j) g).trans (θ j))
      have hσ : ∀ j < n, ∀ a b,
          E (s j) (s (j+1)) (σ j a) (σ (j+1) b) ↔ E (s j) (s (j+1)) a b := by
        intro j hj a b
        obtain ⟨a',rfl⟩ := (θ j).surjective a
        obtain ⟨b',rfl⟩ := (θ (j+1)).surjective b
        simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply]
        rw [hθ j hj, hθ j hj, ← Nat.add_assoc]
        exact C.stable _ _ _ _
      apply p.invariance hσ hp (le_max_left _ _)
      intro j hj
      by_cases hji : j = i
      · subst j; simp [σ]
      · simp only [Function.update_of_ne hji, σ, Equiv.trans_apply, hf g hg j hj,
          Equiv.apply_symm_apply]
    obtain ⟨y,hy⟩ := C.close (k+t i) P F hF hinv
    refine ⟨θ (t i+1) y, fun x => ?_⟩
    obtain ⟨z,rfl⟩ := (θ (t i)).surjective x
    exact (hθ (t i) (by unfold n; omega) z y).trans (hy z)

end Direct
