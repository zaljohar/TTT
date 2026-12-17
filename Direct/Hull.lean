import Direct.Semantics
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.DeriveCountable

/-!
# Countable elementary hulls and erasure with a shift

We construct a single countable subset of the common carrier that is closed
under an external list operation and under the witnesses required for
Tarski–Vaught, extensionality and comprehension. All finite lists of
parameters occur at some stage. A separate lemma erases types in a model
already equipped with a bijective shift.
-/

namespace Direct
noncomputable section

deriving instance Countable for Form

namespace Erasure
variable {M : Type} {E : ℕ → ℕ → M → M → Prop} (f : M ≃ M)

def up : ℕ → M ≃ M
  | 0 => Equiv.refl M
  | n+1 => (up n).trans f

def mem (E : ℕ → ℕ → M → M → Prop) (x y : M) : Prop := E 0 1 x (f y)

variable (hf : ∀ i j x y, E (i+1) (j+1) (f x) (f y) ↔ E i j x y)
include hf

theorem mem_up (n : ℕ) (x y : M) :
    E n (n+1) (up f n x) (up f (n+1) y) ↔ mem f E x y := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact (hf n (n+1) _ _).trans ih

theorem truth (t : ℕ → ℕ) (p : Form) (hp : p.Strat t) (v : ℕ → M) :
    p.eval E t (fun j => up f (t j) (v j)) ↔ p.holds (mem f E) v := by
  induction p generalizing v with
  | bot => exact Iff.rfl
  | eq i j =>
    change t i = t j at hp
    change up f (t i) (v i) = up f (t j) (v j) ↔ v i = v j
    rw [hp]
    exact (up f (t j)).injective.eq_iff
  | mem i j =>
    change t j = t i + 1 at hp
    simp only [Form.eval, hp]
    exact mem_up f hf _ _ _
  | imp p q ih jh =>
    change p.Strat t ∧ q.Strat t at hp
    exact imp_congr (ih hp.1 v) (jh hp.2 v)
  | ex i p ih =>
    have au (x : M) :
        Function.update (fun j => up f (t j) (v j)) i (up f (t i) x) =
        fun j => up f (t j) (Function.update v i x j) := by
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp [Function.update_of_ne h]
    simp only [Form.holds, Form.eval]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨x,rfl⟩ := (up f (t i)).surjective z
      rw [au] at hz
      exact ⟨x,(ih hp _).mp hz⟩
    · rintro ⟨x,hx⟩
      refine ⟨up f (t i) x,?_⟩
      rw [au]
      exact (ih hp _).mpr hx

end Erasure

open Erasure in
/-- Erase the labels of a model carrying a shift. -/
theorem erase_types {M : Type} {E : ℕ → ℕ → M → M → Prop} (h : TTT E)
    (f : M ≃ M) (hf : ∀ i j x y, E (i+1) (j+1) (f x) (f y) ↔ E i j x y) :
    NF (fun x y => E 0 1 x (f y)) := by
  constructor
  · intro y z hyz
    exact f.injective (h.ext 0 1 Nat.zero_lt_one _ _ hyz)
  · rintro v p ⟨t,ht⟩ i
    obtain ⟨y,hy⟩ := h.comp id t strictMono_id (fun j => up f (t j) (v j)) p ht i
    obtain ⟨z,rfl⟩ := (up f (t i+1)).surjective y
    refine ⟨z,fun x => ?_⟩
    have eu : Function.update (fun j => up f (t j) (v j)) i (up f (t i) x) =
        fun j => up f (t j) (Function.update v i x j) := by
      funext j
      by_cases he : j = i
      · subst j; simp
      · simp [Function.update_of_ne he]
    have hx := hy (up f (t i) x)
    rw [eu] at hx
    exact (mem_up f hf (t i) x z).symm.trans (hx.trans (truth f hf t p ht _))


namespace Hull
variable {M : Type} [Nonempty M]
variable (E : ℕ → ℕ → M → M → Prop) (close : List (M × M) → M → Bool → M)

/-- The existential and set witnesses are requested on finite data.
A request with no pair of labels asks for an ordinary existential witness.
A pair of labels asks for the set defined at those two labels. -/
private def request (p : Form) (t : ℕ → ℕ) (v : ℕ → M) (i : ℕ)
    (k : Option (ℕ × ℕ)) (y : M) : Prop :=
  match k with
  | none => p.eval E t (Function.update v i y)
  | some (a,b) => ∀ x, E a b x y ↔ p.eval E t (Function.update v i x)

omit [Nonempty M] in
private theorem eval_congr (p : Form) {t t' : ℕ → ℕ} {v v' : ℕ → M}
    (ht : ∀ j < p.arity, t j = t' j) (hv : ∀ j < p.arity, v j = v' j) :
    p.eval E t v ↔ p.eval E t' v' := by
  induction p generalizing v v' with
  | bot => exact Iff.rfl
  | eq i j =>
    simp only [Form.arity] at hv
    simp only [Form.eval, hv i (by omega), hv j (by omega)]
  | mem i j =>
    simp only [Form.arity] at ht hv
    simp only [Form.eval, hv i (by omega), hv j (by omega), ht i (by omega), ht j (by omega)]
  | imp p q ih jh =>
    simp only [Form.arity] at ht hv
    exact imp_congr
      (ih (fun j hj => ht j (by omega)) (fun j hj => hv j (by omega)))
      (jh (fun j hj => ht j (by omega)) (fun j hj => hv j (by omega)))
  | ex i p ih =>
    simp only [Form.eval]
    apply exists_congr
    intro x
    apply ih ht
    intro j hj
    by_cases hji : j = i
    · subst j; simp
    · simp only [Function.update_of_ne hji]
      exact hv j hj

omit [Nonempty M] in
private theorem request_congr (p : Form) {t t' : ℕ → ℕ} {v v' : ℕ → M}
    (ht : ∀ j < p.arity, t j = t' j) (hv : ∀ j < p.arity, v j = v' j)
    (i : ℕ) (k : Option (ℕ × ℕ)) :
    request E p t v i k = request E p t' v' i k := by
  have he (x : M) : p.eval E t (Function.update v i x) ↔
      p.eval E t' (Function.update v' i x) := by
    apply eval_congr E p ht
    intro j hj
    by_cases hji : j = i
    · subst j; simp
    · simp only [Function.update_of_ne hji]
      exact hv j hj
  funext y
  cases k with
  | none => exact propext (he y)
  | some ab =>
    rcases ab with ⟨a,b⟩
    simp only [request, he]

private abbrev Args (S : Set M) :=
  (p : Form) × (Fin p.arity → ℕ) × (Fin p.arity → S) × ℕ × Option (ℕ × ℕ)

private def witness (S : Set M) (a : Args S) : M :=
  let t := fun j => if h : j < a.1.arity then a.2.1 ⟨j,h⟩ else 0
  let v := fun j => if h : j < a.1.arity then (a.2.2.1 ⟨j,h⟩).val
                    else Classical.choice ‹Nonempty M›
  Classical.epsilon (request E a.1 t v a.2.2.2.1 a.2.2.2.2)

private def distinguish (S : Set M) (a : ℕ × ℕ × S × S) : M :=
  Classical.epsilon (fun x => ¬ (E a.1 a.2.1 x a.2.2.1.val ↔ E a.1 a.2.1 x a.2.2.2.val))

private def external (S : Set M) (a : List (S × S) × S × Bool) : M :=
  close (a.1.map fun z => (z.1.val,z.2.val)) a.2.1.val a.2.2

private def next (S : Set M) : Set M :=
  S ∪ (Set.range (witness E S) ∪
    (Set.range (distinguish E S) ∪ Set.range (external close S)))

private def stage : ℕ → Set M
  | 0 => {Classical.choice ‹Nonempty M›}
  | n+1 => next E close (stage n)

def carrier : Set M := ⋃ n, stage E close n

theorem countable : (carrier E close).Countable := by
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => exact Set.countable_singleton _
  | succ n ih =>
    letI : Countable (stage E close n) := ih.to_subtype
    rw [stage, next]
    exact ih.union ((Set.countable_range _).union
      ((Set.countable_range _).union (Set.countable_range _)))

theorem nonempty : (carrier E close).Nonempty :=
  ⟨_, Set.mem_iUnion.mpr ⟨0, rfl⟩⟩

private theorem mono : Monotone (stage E close) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [stage]
  exact Set.subset_union_left

private theorem bound (v : ℕ → carrier E close) (n : ℕ) :
    ∃ m, ∀ j < n, (v j).val ∈ stage E close m := by
  induction n with
  | zero => exact ⟨0, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (v n).property
    refine ⟨max m k,fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · exact mono E close (le_max_left _ _) (hm j hj)
    · exact mono E close (le_max_right _ _) hk

private theorem list_bound (l : List (M × M))
    (hl : ∀ a ∈ l, a.1 ∈ carrier E close ∧ a.2 ∈ carrier E close) :
    ∃ n, ∀ a ∈ l, a.1 ∈ stage E close n ∧ a.2 ∈ stage E close n := by
  induction l with
  | nil => exact ⟨0,fun _ h => by cases h⟩
  | cons a l ih =>
    obtain ⟨m,hm⟩ := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hl a (List.mem_cons_self ..)).1
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hl a (List.mem_cons_self ..)).2
    refine ⟨m+i+j, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | h
    · exact ⟨mono E close (by omega : i ≤ _) hi, mono E close (by omega : j ≤ _) hj⟩
    · exact ⟨mono E close (by omega : m ≤ _) (hm b h).1,
        mono E close (by omega : m ≤ _) (hm b h).2⟩

omit [Nonempty M] in
private theorem list_lift {S : Set M} (l : List (M × M))
    (hl : ∀ a ∈ l, a.1 ∈ S ∧ a.2 ∈ S) :
    ∃ L : List (S × S), (L.map fun z => (z.1.val,z.2.val)) = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨L,e⟩ := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    have ha := hl a (List.mem_cons_self ..)
    exact ⟨(⟨a.1,ha.1⟩,⟨a.2,ha.2⟩)::L, by rw [List.map_cons,e]⟩

theorem closed (l : List (M × M))
    (hl : ∀ a ∈ l, a.1 ∈ carrier E close ∧ a.2 ∈ carrier E close)
    (x : M) (hx : x ∈ carrier E close) (b : Bool) : close l x b ∈ carrier E close := by
  obtain ⟨n,hn⟩ := list_bound E close l hl
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hx
  obtain ⟨L,e⟩ := list_lift (S := stage E close (max n m)) l (fun a ha =>
    ⟨mono E close (le_max_left _ _) (hn a ha).1, mono E close (le_max_left _ _) (hn a ha).2⟩)
  refine Set.mem_iUnion.mpr ⟨max n m + 1, Or.inr (Or.inr (Or.inr ?_))⟩
  exact ⟨(L, ⟨x,mono E close (le_max_right _ _) hm⟩, b), congrArg (fun z => close z x b) e⟩


private theorem realize (p : Form) (t : ℕ → ℕ) (v : ℕ → carrier E close)
    (i : ℕ) (k : Option (ℕ × ℕ))
    (h : ∃ y, request E p t (fun j => (v j).val) i k y) :
    ∃ y : carrier E close, request E p t (fun j => (v j).val) i k y.val := by
  obtain ⟨n, hn⟩ := bound E close v p.arity
  let a : Args (stage E close n) :=
    ⟨p, (fun j => t j.val), (fun j => ⟨(v j.val).val,hn _ j.isLt⟩), i, k⟩
  let t' := fun j => if j < p.arity then t j else 0
  let v' := fun j => if j < p.arity then (v j).val else Classical.choice ‹Nonempty M›
  have eq : request E p t (fun j => (v j).val) i k = request E p t' v' i k :=
    request_congr E p (fun j hj => (if_pos hj).symm) (fun j hj => (if_pos hj).symm) i k
  let y := Classical.epsilon (request E p t (fun j => (v j).val) i k)
  have hy : y ∈ carrier E close := by
    refine Set.mem_iUnion.mpr ⟨n+1,Or.inr (Or.inl ⟨a,?_⟩)⟩
    unfold y
    rw [eq]
    simp [witness, a, t', v']
  exact ⟨⟨y,hy⟩,Classical.epsilon_spec h⟩

abbrev subrel (S : Set M) (i j : ℕ) (x y : S) : Prop := E i j x.val y.val

omit [Nonempty M] in
private theorem update {S : Set M} (v : ℕ → S) (i : ℕ) (x : S) :
    (fun j => (Function.update v i x j).val) =
    Function.update (fun j => (v j).val) i x.val := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [Function.update_of_ne h]

/-- Tarski–Vaught for the whole formula language on the generated subset. -/
theorem elementary (p : Form) (t : ℕ → ℕ) (v : ℕ → carrier E close) :
    p.eval (subrel E (carrier E close)) t v ↔ p.eval E t (fun j => (v j).val) := by
  induction p generalizing v with
  | bot | mem => exact Iff.rfl
  | eq i j => exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
  | imp p q ih jh => exact imp_congr (ih v) (jh v)
  | ex i p ih =>
    simp only [Form.eval]
    constructor
    · rintro ⟨x,hx⟩
      rw [ih, update] at hx
      exact ⟨x.val,hx⟩
    · intro hx
      obtain ⟨x,hw⟩ := realize E close p t v i none hx
      refine ⟨x,?_⟩
      rw [ih, update]; exact hw

theorem ttt (h : TTT E) : TTT (subrel E (carrier E close)) := by
  constructor
  · intro i j hij y z hyz
    apply Subtype.ext
    apply h.ext i j hij
    intro x
    by_contra bad
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp y.property
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp z.property
    let a : ℕ × ℕ × stage E close (max m n) × stage E close (max m n) :=
      (i,j,⟨y.val,mono E close (le_max_left _ _) hm⟩,⟨z.val,mono E close (le_max_right _ _) hn⟩)
    let u := distinguish E _ a
    have hu : u ∈ carrier E close :=
      Set.mem_iUnion.mpr ⟨max m n+1,Or.inr (Or.inr (Or.inl ⟨a,rfl⟩))⟩
    have hbad : ¬ (E i j u y.val ↔ E i j u z.val) :=
      Classical.epsilon_spec (p := fun w => ¬ (E i j w y.val ↔ E i j w z.val)) ⟨x,bad⟩
    exact hbad (hyz ⟨u,hu⟩)
  · intro s t hs v p hp i
    obtain ⟨y,hy⟩ := realize E close p (s ∘ t) v i (some (s (t i), s (t i+1)))
      (h.comp s t hs (fun j => (v j).val) p hp i)
    refine ⟨y,fun x => ?_⟩
    rw [elementary, update]
    exact hy x.val

end Hull

/-- A countable common-carrier submodel, closed under the supplied
operation on a finite partial correspondence, one point and one direction. -/
theorem countable_hull {M : Type} [Nonempty M] {E : ℕ → ℕ → M → M → Prop}
    (h : TTT E) (close : List (M × M) → M → Bool → M) :
    ∃ S : Set M, S.Countable ∧ S.Nonempty ∧
      (∀ l : List (M × M), (∀ a ∈ l, a.1 ∈ S ∧ a.2 ∈ S) → ∀ x ∈ S, ∀ b, close l x b ∈ S) ∧
      TTT (fun i j (x y : S) => E i j x.val y.val) :=
  ⟨Hull.carrier E close, Hull.countable E close, Hull.nonempty E close,
    Hull.closed E close, Hull.ttt E close h⟩

end
end Direct
