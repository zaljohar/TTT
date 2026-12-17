import Direct.Partial
import Mathlib.Data.Set.Countable

/-! A simultaneous, countable back-and-forth construction. A single
saturated extension supplies the witnesses for all finite steps. The
countable hull is chosen closed under the two witness functions. -/
noncomputable section
namespace Direct
namespace BackForth

variable {M : Type} [Nonempty M] {E : ℕ → ℕ → M → M → Prop}

/-- true requests a new source, false requests a new target. -/
def close (sat : Saturated E) (l : List (M × M)) (x : M) (b : Bool) : M := by
  classical
  exact if h : Partial E l then
    if b then (h.forth sat x).choose else (h.back sat x).choose
  else x

def put (l : List (M × M)) (x y : M) (b : Bool) :=
  (if b then (x,y) else (y,x)) :: l

theorem put_valid (sat : Saturated E) (l : List (M × M)) (h : Partial E l)
    (x : M) (b : Bool) : Partial E (put l x (close sat l x b) b) := by
  cases b
  · simpa [put, close, h] using (h.back sat x).choose_spec
  · simpa [put, close, h] using (h.forth sat x).choose_spec

variable (S : Set M)

def Inside (l : List (M × M)) : Prop := ∀ a ∈ l, a.1 ∈ S ∧ a.2 ∈ S

def Closed (sat : Saturated E) : Prop :=
  ∀ l, Inside S l → ∀ x ∈ S, ∀ b, close sat l x b ∈ S

variable {S}

structure Stage (E : ℕ → ℕ → M → M → Prop) (S : Set M) where
  l : List (M × M)
  valid : Partial E l
  inside : Inside S l

variable {sat : Saturated E}

def extend (h : Closed S sat) (a : Stage E S) (x : S) (b : Bool) : Stage E S where
  l := put a.l x (close sat a.l x b) b
  valid := put_valid sat a.l a.valid x b
  inside := by
    intro z hz
    rcases List.mem_cons.mp hz with he | hz
    · subst z
      have := h a.l a.inside x x.property b
      cases b
      · exact ⟨this,x.property⟩
      · exact ⟨x.property,this⟩
    · exact a.inside z hz

def stages (amb : Ramsey.Ambiguous E) (h : Closed S sat) (s : ℕ → S) : ℕ → Stage E S
  | 0 => ⟨[], Partial.nil amb, by simp [Inside]⟩
  | n+1 => extend h (extend h (stages amb h s n) (s n) true) (s n) false

/-- The partial maps need not be single-valued lists syntactically.
Preservation of equality makes their union the graph of a bijection. -/
theorem isomorphism (amb : Ramsey.Ambiguous E) (h : Closed S sat)
    (count : S.Countable) (ne : S.Nonempty) :
    ∃ f : S ≃ S, ∀ i j (x y : S),
      E (i+1) (j+1) (f x).val (f y).val ↔ E i j x.val y.val := by
  haveI : Countable S := count
  haveI : Nonempty S := ne.to_subtype
  obtain ⟨s, hs⟩ := exists_surjective_nat S
  let a := stages amb h s
  have step (n : ℕ) : (a n).l ⊆ (a (n+1)).l := by
    intro z hz
    simp only [a, stages, extend, put, List.mem_cons]
    exact Or.inr (Or.inr hz)
  have mono {n m : ℕ} (hn : n ≤ m) : (a n).l ⊆ (a m).l := by
    induction m, hn using Nat.le_induction with
    | base => exact fun {_} h => h
    | succ m _ ih => exact fun {_} e => step m (ih e)
  let P (x y : S) := ∃ n, (x.val,y.val) ∈ (a n).l
  have domain (x : S) : ∃ y, P x y := by
    obtain ⟨n, rfl⟩ := hs x
    exact ⟨⟨close sat (a n).l (s n) true, h _ (a n).inside _ (s n).property true⟩, n+1,
      List.mem_cons_of_mem _ List.mem_cons_self⟩
  have range (y : S) : ∃ x, P x y := by
    obtain ⟨n, rfl⟩ := hs y
    let u := extend h (a n) (s n) true
    exact ⟨⟨close sat u.l (s n) false, h _ u.inside _ (s n).property false⟩, n+1,
      List.mem_cons_self⟩
  have eq {x y z w : S} (p : P x y) (q : P z w) : x = z ↔ y = w := by
    obtain ⟨n, hn⟩ := p
    obtain ⟨m, hm⟩ := q
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact (a (max n m)).valid.eq_iff (mono (le_max_left _ _) hn) (mono (le_max_right _ _) hm)
  choose f hf using domain
  have bij : Function.Bijective f := by
    refine ⟨fun x y => (eq (hf x) (hf y)).mpr, fun y => ?_⟩
    obtain ⟨x, hx⟩ := range y
    exact ⟨x, (eq (hf x) hx).mp rfl⟩
  refine ⟨Equiv.ofBijective f bij, ?_⟩
  intro i j x y
  obtain ⟨n, hn⟩ := hf x
  obtain ⟨m, hm⟩ := hf y
  exact ((a (max n m)).valid.mem_iff (mono (le_max_left _ _) hn)
    (mono (le_max_right _ _) hm) i j).symm

end BackForth
end Direct
