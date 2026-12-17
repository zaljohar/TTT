import Direct.Syntax
import Direct.Fubini

/-!
# From a tangled model to an ordinary NF model

This is a semantic implementation of the shift argument. Instead of separately
constructing indiscernibles and a chain of elementary extensions, take the
finitely coordinate-dependent part of a power, modulo the ultrafilter of
`Direct.Fubini`. This admits a genuine shift in both directions. Finite
dependence is stable under pointwise classical witness selection, which is
what makes the existential step in the truth lemma work.
-/
namespace Direct
namespace Collapse
open Filter Fubini

noncomputable section
universe u v w
variable {M : Type u} {A : Type v} {B : Type w}

abbrev Env := ℤ → ℕ

/-- A cylinder function is determined by a bounded interval of coordinates. -/
def Cyl (f : Env → A) : Prop :=
  ∃ n : ℕ, ∀ w v : Env, (∀ i : ℤ, -(n:ℤ) ≤ i → i ≤ n → w i = v i) → f w = f v

theorem Cyl.const (a : A) : Cyl (fun _ => a) :=
  ⟨0, fun _ _ _ => rfl⟩

theorem Cyl.coord (i : ℤ) : Cyl (fun w => w i) :=
  ⟨i.natAbs, fun _ _ h => h i (by omega) (by omega)⟩

theorem Cyl.map {f : Env → A} (hf : Cyl f) (g : A → B) :
    Cyl (fun w => g (f w)) := by
  obtain ⟨n,hn⟩ := hf
  exact ⟨n, fun w v h => congrArg g (hn w v h)⟩

theorem Cyl.map₂ {C : Type*} {f : Env → A} {g : Env → B}
    (hf : Cyl f) (hg : Cyl g) (h : A → B → C) :
    Cyl (fun w => h (f w) (g w)) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  refine ⟨n+m, fun w v hw => ?_⟩
  dsimp only
  rw [hn w v (fun k _ _ => hw k (by omega) (by omega)),
      hm w v (fun k _ _ => hw k (by omega) (by omega))]

def shift (t : ℤ) (w : Env) : Env := fun i => w (i+t)

theorem Cyl.shifted {f : Env → A} (hf : Cyl f) (t : ℤ) :
    Cyl (fun w => f (shift t w)) := by
  obtain ⟨n,hn⟩ := hf
  refine ⟨n+t.natAbs, fun w v h => hn _ _ ?_⟩
  intro i _ _
  exact h (i+t) (by omega) (by omega)

@[simp] theorem shift_shift (t s : ℤ) (w : Env) :
    shift s (shift t w) = shift (s+t) w := by
  funext i
  simp [shift, add_assoc]

@[simp] theorem shift_zero (w : Env) : shift 0 w = w := by
  funext i
  simp [shift]

/-- Choose an actual increasing reindexing at each environment. At each
fixed standard coordinate it agrees almost everywhere with the raw sample. -/
def seq (w : Env) : ℕ → ℕ
  | 0 => w 0
  | i+1 => max (seq w i + 1) (w (↑i+1))

theorem seq_strict (w : Env) : StrictMono (seq w) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rw [seq]
  omega

theorem seq_cyl (i : ℕ) : Cyl (fun w => seq w i) := by
  induction i with
  | zero => exact Cyl.coord 0
  | succ i ih => exact ih.map₂ (Cyl.coord (↑i+1)) (fun a b => max (a+1) b)

theorem seq_ae (i : ℕ) : ∀ᶠ w in U, seq w i = w i := by
  induction i with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ i ih =>
    refine (ih.and (grow i)).mono fun w hw => ?_
    rw [seq, hw.1, max_eq_right (Nat.succ_le_of_lt hw.2)]
    exact congrArg w (by omega)

structure Rep (M : Type u) where
  val : Env → M
  cyl : Cyl val

def Rep.trans (x : Rep M) (t : ℤ) : Rep M :=
  ⟨fun w => x.val (shift t w), x.cyl.shifted t⟩

@[simp] theorem Rep.trans_val (x : Rep M) (t : ℤ) (w : Env) :
    (x.trans t).val w = x.val (shift t w) := rfl

@[simp] theorem Rep.cancel (x : Rep M) (t : ℤ) : (x.trans t).trans (-t) = x := by
  cases x with
  | mk v h =>
    unfold trans
    simp

def same (M : Type u) : Setoid (Rep M) where
  r x y := ∀ᶠ w in U, x.val w = y.val w
  iseqv := by
    constructor
    · exact fun _ => Eventually.of_forall fun _ => rfl
    · exact fun h => h.mono fun _ he => he.symm
    · exact fun h k => (h.and k).mono fun _ he => he.1.trans he.2

abbrev Base (M : Type u) := Quotient (same M)

def atRank (i : ℕ) (x : Rep M) : Base M := Quotient.mk (same M) (x.trans (-(i:ℤ)))

theorem onto (i : ℕ) : Function.Surjective (atRank (M := M) i) := by
  intro q
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
  exact ⟨x.trans i, by simp [atRank]⟩

theorem atRank_eq (i : ℕ) (x y : Rep M) :
    atRank i x = atRank i y ↔ ∀ᶠ w in U, x.val w = y.val w := by
  unfold atRank
  rw [Quotient.eq]
  exact move (-(i:ℤ)) (fun w => x.val w = y.val w) (x.cyl.map₂ y.cyl Eq)

def raw (E : ℕ → ℕ → M → M → Prop) (x y : Rep M) (w : Env) : Prop :=
  E (w 0) (w 1) (x.val w) (y.val (shift 1 w))

theorem raw_cyl (E : ℕ → ℕ → M → M → Prop) (x y : Rep M) : Cyl (raw E x y) :=
  ((Cyl.coord 0).map₂ (Cyl.coord 1) E).map₂
    (x.cyl.map₂ (y.cyl.shifted 1) Prod.mk) (fun e a => e a.1 a.2)

def rel (E : ℕ → ℕ → M → M → Prop) : Base M → Base M → Prop :=
  Quotient.lift₂ (s₁ := same M) (s₂ := same M) (fun x y => ∀ᶠ w in U, raw E x y w) (by
    intro x y z t hx hy
    change ∀ᶠ w in U, x.val w = z.val w at hx
    have hy' := (move 1 (fun w => y.val w = t.val w) (y.cyl.map₂ t.cyl Eq)).mpr hy
    apply propext
    apply eventually_congr
    refine (hx.and hy').mono fun w hw => ?_
    change _ ∧ y.val (shift 1 w) = t.val (shift 1 w) at hw
    unfold raw
    rw [hw.1, hw.2])

theorem atRank_rel (E : ℕ → ℕ → M → M → Prop) (i : ℕ) (x y : Rep M) :
    rel E (atRank i x) (atRank (i+1) y) ↔
      ∀ᶠ w in U, E (seq w i) (seq w (i+1)) (x.val w) (y.val w) := by
  let p := raw E (x.trans (-(i:ℤ))) (y.trans (-(↑(i+1:ℕ):ℤ)))
  change (∀ᶠ w in U, p w) ↔ _
  refine (move i p (raw_cyl E _ _)).symm.trans ?_
  apply eventually_congr
  refine ((seq_ae i).and (seq_ae (i+1))).mono fun w hw => ?_
  change p (shift i w) ↔ _
  rw [hw.1, hw.2]
  have he : -(↑(i+1:ℕ):ℤ) + (1 + (i:ℤ)) = 0 := by omega
  simp only [p, raw, Rep.trans_val, shift_shift, he, neg_add_cancel, shift_zero]
  simp [shift, add_comm]

variable {E : ℕ → ℕ → M → M → Prop}

def read (a : ℕ → Rep M) (w : Env) (i : ℕ) : M := (a i).val w

def lower (t : ℕ → ℕ) (a : ℕ → Rep M) (i : ℕ) : Base M := atRank (t i) (a i)

theorem read_update (a : ℕ → Rep M) (w : Env) (i : ℕ) (x : Rep M) :
    read (Function.update a i x) w = Function.update (read a w) i (x.val w) := by
  funext j
  by_cases h : j = i
  · subst j; simp [read]
  · simp [read, Function.update_of_ne h]

theorem lower_update (t : ℕ → ℕ) (a : ℕ → Rep M) (i : ℕ) (x : Rep M) :
    lower t (Function.update a i x) = Function.update (lower t a) i (atRank (t i) x) := by
  funext j
  by_cases h : j = i
  · subst j; simp [lower]
  · simp [lower, Function.update_of_ne h]

/-- Uniform dependence even when additional parameters are varied freely.
The extra parameter type is extended by one factor M at each binder. -/
theorem eval_cyl (E : ℕ → ℕ → M → M → Prop) (t : ℕ → ℕ) (p : Form)
    {D : Type u} (a : Env → D → ℕ → M)
    (ha : ∀ i, Cyl (fun w d => a w d i)) :
    Cyl (fun w d => p.eval E (seq w ∘ t) (a w d)) := by
  induction p generalizing D with
  | bot => exact Cyl.const (fun _ => False)
  | eq i j => exact (ha i).map₂ (ha j) (fun x y d => x d = y d)
  | mem i j =>
    exact ((seq_cyl (t i)).map₂ (seq_cyl (t j)) E).map₂
      ((ha i).map₂ (ha j) Prod.mk) (fun e z d => e (z.1 d) (z.2 d))
  | imp p q ih jh =>
    exact (ih a ha).map₂ (jh a ha) (fun f g d => f d → g d)
  | ex i p ih =>
    let b := fun (w : Env) (d : D × M) => Function.update (a w d.1) i d.2
    have hb : ∀ j, Cyl (fun w d => b w d j) := by
      intro j
      by_cases h : j = i
      · subst j
        simp only [b, Function.update_self]
        exact Cyl.const _
      · simp only [b, Function.update_of_ne h]
        exact (ha j).map (fun f (d : D × M) => f d.1)
    exact (ih b hb).map (fun f d => ∃ y, f (d,y))

theorem instance_cyl (E : ℕ → ℕ → M → M → Prop) (t : ℕ → ℕ) (p : Form)
    (a : ℕ → Rep M) (i : ℕ) :
    Cyl (fun w x => p.eval E (seq w ∘ t) (Function.update (read a w) i x)) := by
  apply eval_cyl E t p (fun w x => Function.update (read a w) i x)
  intro j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact Cyl.const _
  · simp only [Function.update_of_ne h]
    exact (a j).cyl.map (fun v (_ : M) => v)

variable [Nonempty M]

def pick (p : Env → M → Prop) (hp : Cyl p) : Rep M :=
  ⟨fun w => Classical.epsilon (p w), hp.map Classical.epsilon⟩

theorem pick_spec {p : Env → M → Prop} {hp : Cyl p} {w : Env}
    (h : ∃ x, p w x) : p w ((pick p hp).val w) :=
  Classical.epsilon_spec h

/-- Universal quantification over the quotient can test all pointwise
arguments because a failure would have a finite-coordinate witness. -/
theorem ae_all {p : Env → M → Prop} (hp : Cyl p)
    (h : ∀ x : Rep M, ∀ᶠ w in U, p w (x.val w)) :
    ∀ᶠ w in U, ∀ z, p w z := by
  let q := fun w z => ¬ p w z
  have hq : Cyl q := hp.map (fun f z => ¬ f z)
  refine (h (pick q hq)).mono fun w hw z => ?_
  by_contra hz
  exact (pick_spec (hp := hq) (p := q) (w := w) ⟨z,hz⟩) hw

/-- The truth lemma. Each free variable of type i is read at rank i.
The existential branch uses a witness function still in the cylinder part. -/
theorem truth (E : ℕ → ℕ → M → M → Prop) (t : ℕ → ℕ) (p : Form)
    (hp : p.Strat t) (a : ℕ → Rep M) :
    p.holds (rel E) (lower t a) ↔
      ∀ᶠ w in U, p.eval E (seq w ∘ t) (read a w) := by
  induction p generalizing a with
  | bot =>
    change False ↔ ∀ᶠ (_ : Env) in U, False
    exact eventually_const.symm
  | eq i j =>
    change t i = t j at hp
    change atRank (t i) (a i) = atRank (t j) (a j) ↔ _
    rw [← hp]
    exact atRank_eq (t i) (a i) (a j)
  | mem i j =>
    change t j = t i + 1 at hp
    change rel E (atRank (t i) (a i)) (atRank (t j) (a j)) ↔
      ∀ᶠ w in U, E (seq w (t i)) (seq w (t j)) ((a i).val w) ((a j).val w)
    rw [hp]
    exact atRank_rel E (t i) (a i) (a j)
  | imp p q ih jh =>
    change p.Strat t ∧ q.Strat t at hp
    change (p.holds (rel E) (lower t a) → q.holds (rel E) (lower t a)) ↔
      ∀ᶠ w in U, (p.eval E (seq w ∘ t) (read a w) → q.eval E (seq w ∘ t) (read a w))
    rw [ih hp.1 a, jh hp.2 a, Ultrafilter.eventually_imp]
  | ex i p ih =>
    change p.Strat t at hp
    change (∃ z, p.holds (rel E) (Function.update (lower t a) i z)) ↔
      ∀ᶠ w in U, ∃ x, p.eval E (seq w ∘ t) (Function.update (read a w) i x)
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨x,rfl⟩ := onto (t i) z
      rw [← lower_update, ih hp] at hz
      refine hz.mono fun w hw => ⟨x.val w, ?_⟩
      rw [read_update] at hw
      exact hw
    · intro h
      let P := fun w x => p.eval E (seq w ∘ t) (Function.update (read a w) i x)
      have hP : Cyl P := instance_cyl E t p a i
      let x := pick P hP
      refine ⟨atRank (t i) x, ?_⟩
      rw [← lower_update, ih hp]
      refine h.mono fun w hw => ?_
      rw [read_update]
      exact pick_spec (p := P) (hp := hP) (w := w) hw

theorem rel_ext (h : TTT E) (y z : Base M)
    (hyz : ∀ x, rel E x y ↔ rel E x z) : y = z := by
  obtain ⟨b, rfl⟩ := onto 1 y
  obtain ⟨c, rfl⟩ := onto 1 z
  let P := fun w x =>
    E (seq w 0) (seq w 1) x (b.val w) ↔ E (seq w 0) (seq w 1) x (c.val w)
  have hp : Cyl P :=
    ((seq_cyl 0).map₂ (seq_cyl 1) E).map₂ (b.cyl.map₂ c.cyl Prod.mk)
      (fun e a x => e x a.1 ↔ e x a.2)
  have hv : ∀ x : Rep M, ∀ᶠ w in U, P w (x.val w) := by
    intro x
    have hv := hyz (atRank 0 x)
    rw [atRank_rel E 0 x b, atRank_rel E 0 x c] at hv
    simp only [P, iff_iff_implies_and_implies, eventually_and, Ultrafilter.eventually_imp]
    exact ⟨hv.mp, hv.mpr⟩
  rw [atRank_eq]
  exact (ae_all hp hv).mono fun w hw =>
    h.ext (seq w 0) (seq w 1) (seq_strict w Nat.zero_lt_one) _ _ hw

theorem rel_comp (h : TTT E) (v : ℕ → Base M) (p : Form)
    (hp : ∃ t, p.Strat t) (i : ℕ) :
    ∃ y, ∀ x, rel E x y ↔ p.holds (rel E) (Function.update v i x) := by
  obtain ⟨t,ht⟩ := hp
  have hall : ∀ j, ∃ a : Rep M, atRank (t j) a = v j := fun j => onto (t j) (v j)
  let a := fun j => Classical.choose (hall j)
  have hv : lower t a = v := funext fun j => Classical.choose_spec (hall j)
  rw [← hv]
  let P := fun w y => ∀ x, E (seq w (t i)) (seq w (t i+1)) x y ↔
    p.eval E (seq w ∘ t) (Function.update (read a w) i x)
  have hP : Cyl P :=
    ((seq_cyl (t i)).map₂ (seq_cyl (t i+1)) E).map₂ (instance_cyl E t p a i)
      (fun e f y => ∀ x, e x y ↔ f x)
  let b := pick P hP
  have hb : ∀ w, P w (b.val w) := fun w =>
    pick_spec (p := P) (hp := hP) (w := w) (h.comp (seq w) t (seq_strict w) (read a w) p ht i)
  refine ⟨atRank (t i + 1) b, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := onto (t i) x
  rw [atRank_rel, ← lower_update, truth E t p ht]
  apply eventually_congr
  refine Eventually.of_forall fun w => ?_
  rw [read_update]
  exact hb w (z.val w)

theorem model (h : TTT E) : NF (rel E) :=
  ⟨rel_ext h, rel_comp h⟩

end
end Collapse

universe u

/-- A model of tangled type theory yields a model of Quine's New Foundations.
No model-existence assumption besides the supplied TTT structure is used. -/
theorem nf_of_ttt {M : Type u} [Nonempty M] {E : ℕ → ℕ → M → M → Prop}
    (h : TTT E) : ∃ N : Type u, Nonempty N ∧ ∃ R : N → N → Prop, NF R := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let b : Collapse.Rep M := ⟨fun _ => x, Collapse.Cyl.const x⟩
  exact ⟨Collapse.Base M, ⟨Collapse.atRank 0 b⟩, Collapse.rel E, Collapse.model h⟩

end Direct
