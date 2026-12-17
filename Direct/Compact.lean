import Direct.Ramsey
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Finset.Basic

/-!
# Ultraproduct compactness for full ambiguity

All factors use a common external carrier. Relations can vary with the index
of the factor. We prove the truth lemma directly for the syntax in use.
-/
namespace Direct.Compact
open Filter

noncomputable section
universe u
variable {M : Type} {ι : Type u} (U : Ultrafilter ι)

def same (U : Ultrafilter ι) (M : Type) : Setoid (ι → M) where
  r x y := ∀ᶠ a in U, x a = y a
  iseqv := by
    constructor
    · exact fun _ => Eventually.of_forall fun _ => rfl
    · exact fun h => h.mono fun _ he => he.symm
    · exact fun h k => (h.and k).mono fun _ he => he.1.trans he.2

abbrev Model (U : Ultrafilter ι) (M : Type) := Quotient (same U M)

def mk (x : ι → M) : Model U M := Quotient.mk (same U M) x

theorem mk_eq (x y : ι → M) : mk U x = mk U y ↔ ∀ᶠ a in U, x a = y a :=
  Quotient.eq

theorem surj : Function.Surjective (mk (M := M) U) :=
  Quotient.mk_surjective

theorem lift_val (v : ℕ → Model U M) : ∃ w : ℕ → ι → M, mk U ∘ w = v :=
  ⟨fun n => (v n).out, funext fun _ => Quotient.out_eq _⟩

variable (E : ι → ℕ → ℕ → M → M → Prop)

def rel (i j : ℕ) : Model U M → Model U M → Prop :=
  Quotient.lift₂ (s₁ := same U M) (s₂ := same U M)
    (fun x y => ∀ᶠ a in U, E a i j (x a) (y a)) (by
      intro x y z t hx hy
      change ∀ᶠ a in U, x a = z a at hx
      change ∀ᶠ a in U, y a = t a at hy
      apply propext
      apply eventually_congr
      exact (hx.and hy).mono fun a h => by rw [h.1,h.2])

theorem rel_mk (i j : ℕ) (x y : ι → M) :
    rel U E i j (mk U x) (mk U y) ↔ ∀ᶠ a in U, E a i j (x a) (y a) :=
  Iff.rfl

private theorem read_update (v : ℕ → ι → M) (i : ℕ) (x : ι → M) (a : ι) :
    (fun n => Function.update v i x n a) =
      Function.update (fun n => v n a) i (x a) :=
  Function.comp_update (fun f : ι → M => f a) v i x

variable [Nonempty M]

private theorem all_ae {X : Type} [Nonempty X] (P : ι → X → Prop)
    (h : ∀ x : ι → X, ∀ᶠ a in U, P a (x a)) : ∀ᶠ a in U, ∀ x, P a x := by
  let f := fun a => Classical.epsilon (fun x => ¬ P a x)
  refine (h f).mono fun a ha x => ?_
  by_contra hn
  exact Classical.epsilon_spec (p := fun y => ¬ P a y) (Exists.intro x hn) ha

private theorem ex_ae (i : ℕ) (v : ℕ → ι → M)
    (Q : (ℕ → Model U M) → Prop) (P : ι → (ℕ → M) → Prop)
    (ih : ∀ w : ℕ → ι → M, Q (mk U ∘ w) ↔ ∀ᶠ a in U, P a (fun n => w n a)) :
    (∃ y, Q (Function.update (mk U ∘ v) i y)) ↔
      ∀ᶠ a in U, ∃ x, P a (Function.update (fun n => v n a) i x) := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := surj U z
    rw [← Function.comp_update,ih] at hz
    refine hz.mono fun a ha => ⟨x a,?_⟩
    rw [read_update] at ha
    exact ha
  · intro h
    let x := fun a => Classical.epsilon (fun y => P a (Function.update (fun n => v n a) i y))
    refine ⟨mk U x, ?_⟩
    rw [← Function.comp_update,ih]
    refine h.mono fun a ha => ?_
    rw [read_update]
    exact Classical.epsilon_spec ha

/-- Łoś's theorem for the indexed membership language. -/
theorem los (p : Form) (t : ℕ → ℕ) (v : ℕ → ι → M) :
    p.eval (rel U E) t (mk U ∘ v) ↔ ∀ᶠ a in U, p.eval (E a) t (fun n => v n a) := by
  induction p generalizing v with
  | bot => exact (eventually_const (f := U.toFilter) (p := False)).symm
  | eq i j => exact mk_eq U (v i) (v j)
  | mem i j => exact rel_mk U E (t i) (t j) (v i) (v j)
  | imp p q ih jh => simp only [Form.eval, ih, jh, Ultrafilter.eventually_imp]
  | ex i p ih => exact ex_ae U i v (p.eval (rel U E) t) (fun a => p.eval (E a) t) ih

/-- Full tangled comprehension and extensionality survive ultraproducts. -/
theorem ttt (h : ∀ a, TTT (E a)) : TTT (rel U E) := by
  constructor
  · intro i j hij y z hyz
    obtain ⟨b,rfl⟩ := surj U y
    obtain ⟨c,rfl⟩ := surj U z
    let P := fun a x => E a i j x (b a) ↔ E a i j x (c a)
    have hp : ∀ x : ι → M, ∀ᶠ a in U, P a (x a) := by
      intro x
      have hh := hyz (mk U x)
      rw [rel_mk, rel_mk] at hh
      simp only [P, iff_iff_implies_and_implies, eventually_and, Ultrafilter.eventually_imp]
      exact ⟨hh.mp,hh.mpr⟩
    rw [mk_eq]
    exact (all_ae U P hp).mono fun a ha => (h a).ext i j hij _ _ ha
  · intro s t hs v p hp i
    obtain ⟨w,rfl⟩ := lift_val U v
    have exists_witness := fun a => (h a).comp s t hs (fun n => w n a) p hp i
    obtain ⟨y,hy⟩ := Classical.axiomOfChoice exists_witness
    refine ⟨mk U y,fun x => ?_⟩
    obtain ⟨z,rfl⟩ := surj U x
    rw [rel_mk, ← Function.comp_update, los]
    apply eventually_congr
    refine Eventually.of_forall fun a => ?_
    rw [read_update]
    exact hy a (z a)

/-- Łoś for the auxiliary language allowing mixed membership links. -/
theorem test_los (p : Test) (v : ℕ → ι → M) :
    p.eval (rel U E) (mk U ∘ v) ↔ ∀ᶠ a in U, p.eval (E a) (fun n => v n a) := by
  induction p generalizing v with
  | bot => exact (eventually_const (f := U.toFilter) (p := False)).symm
  | eq i j => exact mk_eq U (v i) (v j)
  | rel i j x y => exact rel_mk U E i j (v x) (v y)
  | imp p q ih jh => simp only [Test.eval, ih, jh, Ultrafilter.eventually_imp]
  | ex i p ih =>
    exact ex_ae U i v (fun v => p.eval (rel U E) v)
      (fun a v => p.eval (E a) v) ih

theorem valid_los (p : Test) :
    (∀ v, p.eval (rel U E) v) ↔ ∀ᶠ a in U, ∀ v, p.eval (E a) v := by
  constructor
  · intro h
    apply all_ae U (fun a v => p.eval (E a) v)
    intro w
    exact (test_los U E p (fun i a => w a i)).mp (h _)
  · intro h v
    obtain ⟨w,rfl⟩ := lift_val U v
    exact (test_los U E p w).mpr (h.mono fun _ hv => hv _)

/-- An ambiguity instance must eventually hold at the factors, with no
need to choose one index satisfying all instances at once. -/
theorem ambiguous_ae
    (h : ∀ p : Test, ∀ᶠ a in U, ((∀ v, p.eval (E a) v) ↔ ∀ v, p.shift.eval (E a) v)) :
    Ramsey.Ambiguous (rel U E) := by
  intro p
  rw [valid_los, valid_los]
  exact eventually_congr (h p)

theorem ambiguous (h : ∀ a, Ramsey.Ambiguous (E a)) :
    Ramsey.Ambiguous (rel U E) :=
  ambiguous_ae U E fun p => Eventually.of_forall fun a => h a p

omit [Nonempty M] in
private lemma reindex_eval {R : ℕ → ℕ → M → M → Prop} (s t : ℕ → ℕ) (p : Form)
    (v : ℕ → M) :
    p.eval (fun i j => R (s i) (s j)) t v ↔ p.eval R (s ∘ t) v := by
  induction p generalizing v with
  | bot | eq | mem => exact Iff.rfl
  | imp p q ih jh => exact imp_congr (ih v) (jh v)
  | ex i p ih => exact exists_congr fun x => ih (Function.update v i x)

omit [Nonempty M] in
theorem reindex {R : ℕ → ℕ → M → M → Prop} (h : TTT R) {s : ℕ → ℕ}
    (hs : StrictMono s) : TTT (fun i j => R (s i) (s j)) := by
  constructor
  · intro i j hij
    exact h.ext (s i) (s j) (hs hij)
  intro u t hu v p hp i
  obtain ⟨y,hy⟩ := h.comp (s ∘ u) t (hs.comp hu) v p hp i
  exact ⟨y,fun x => (hy x).trans (reindex_eval s (u ∘ t) p _).symm⟩


/-- The diagonal embedding into an ultrapower is elementary for the
auxiliary test language, even with arbitrary parameters. -/
theorem diagonal {R : ℕ → ℕ → M → M → Prop} (p : Test) (v : ℕ → M) :
    p.eval (rel U (fun _ => R)) (fun i => mk U (fun _ => v i)) ↔ p.eval R v :=
  (test_los U (fun _ => R) p (fun i _ => v i)).trans eventually_const

/-- Compactness for the ambiguity scheme. Index the ultraproduct by finite
sets of tests. The filter above each singleton guarantees each individual
test eventually has the desired truth value equivalence. -/
theorem ambiguity {E : ℕ → ℕ → M → M → Prop} (h : TTT E) :
    ∃ N : Type, Nonempty N ∧ ∃ R : ℕ → ℕ → N → N → Prop, TTT R ∧ Ramsey.Ambiguous R := by
  classical
  let V : Ultrafilter (Finset Test) := Ultrafilter.of atTop
  let s := fun S => (Ramsey.finite_ambiguity E S).choose
  have spec := fun S => (Ramsey.finite_ambiguity E S).choose_spec
  let D := fun S i j => E (s S i) (s S j)
  have hD : ∀ S, TTT (D S) := fun S => reindex h (spec S).1
  refine ⟨Model V M, ⟨mk V (fun _ => Classical.choice ‹Nonempty M›)⟩,
    rel V D, ttt V D hD, ambiguous_ae V D ?_⟩
  intro p
  have hV : V.toFilter ≤ atTop := Ultrafilter.of_le _
  refine ((eventually_ge_atTop ({p} : Finset Test)).filter_mono hV).mono ?_
  intro S hS
  exact (spec S).2 p (Finset.singleton_subset_iff.mp hS)

end
end Direct.Compact
