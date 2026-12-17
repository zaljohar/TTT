import Direct.SatDef

/-!
Extending finite partial elementary maps between a structure and its tail.

The list is stored newest entry first. Earlier entries have smaller indices,
so extending the map is exactly a function update at index `l.length`.
The parameter bound below is semantic. This avoids variable renamings:
it suffices that the truth of each test on both sides is determined by the
displayed tuple. All atomic tests on entries have this property.
-/
noncomputable section
namespace Direct
namespace Partial

variable {M : Type} {E : ℕ → ℕ → M → M → Prop}

def side (b : Bool) (p : Test) : Test := if b then p.shift else p

def holds (E : ℕ → ℕ → M → M → Prop) (b : Bool) (p : Test) (v : ℕ → M) : Prop :=
  (side b p).eval E v

def Bound (E : ℕ → ℕ → M → M → Prop) (n : ℕ) (p : Test) : Prop :=
  ∀ (b : Bool) (v w : ℕ → M), (∀ i, i < n → v i = w i) → (holds E b p v ↔ holds E b p w)

def neg (p : Test) : Test := .imp p .bot

def conj (p q : Test) : Test := neg (.imp p (neg q))

theorem holds_neg (b : Bool) (p : Test) (v : ℕ → M) :
    holds E b (neg p) v ↔ ¬ holds E b p v := by
  cases b <;> exact Iff.rfl

theorem holds_conj (b : Bool) (p q : Test) (v : ℕ → M) :
    holds E b (conj p q) v ↔ holds E b p v ∧ holds E b q v := by
  have h : holds E b (conj p q) v ↔ ¬(holds E b p v → ¬ holds E b q v) := by
    cases b <;> exact Iff.rfl
  rw [h]
  exact ⟨fun f => ⟨Classical.byContradiction fun hn => f (fun hp => (hn hp).elim),
     Classical.byContradiction fun hn => f (fun _ => hn)⟩, fun h f => f h.1 h.2⟩

theorem holds_ex (b : Bool) (p : Test) (n : ℕ) (v : ℕ → M) :
    holds E b (.ex n p) v ↔ ∃ x, holds E b p (Function.update v n x) := by
  cases b <;> exact Iff.rfl

theorem Bound.negate {n : ℕ} {p : Test} (h : Bound E n p) : Bound E n (neg p) := by
  intro b v w h'
  rw [holds_neg, holds_neg, h b v w h']

theorem Bound.bind {n : ℕ} {p : Test} (h : Bound E (n+1) p) : Bound E n (.ex n p) := by
  intro b v w h'
  rw [holds_ex, holds_ex]
  apply exists_congr
  intro x
  apply h
  intro i hi
  by_cases eq : i = n
  · subst i; simp
  rw [Function.update_of_ne eq, Function.update_of_ne eq, h' i (by omega)]

theorem finite_conj {I : Type} (p : I → Test) (F : Finset I) :
    ∃ t : Test, ∀ b v, holds E b t v ↔ ∀ i ∈ F, holds E b (p i) v := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨.imp .bot .bot, ?_⟩
    intro b v
    have ht : holds E b (.imp .bot .bot) v := by
      cases b <;> exact fun h => h
    simp [ht]
  | @insert a F _ ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨conj (p a) q, ?_⟩
    intro b v
    rw [holds_conj, hq, Finset.forall_mem_insert]

def Correspond (E : ℕ → ℕ → M → M → Prop) (n : ℕ) (b : Bool)
    (v w : ℕ → M) : Prop :=
  ∀ p, Bound E n p → (holds E b p v ↔ holds E (!b) p w)

/-- In both directions, any finite conjunction of transferred tests is
realizable by the existential closure on the previous finite tuple. -/
theorem transfer {n : ℕ} {b : Bool} {v w : ℕ → M}
    (h : Correspond E n b v w) (sat : Saturated E) (x : M) :
    ∃ y : M, Correspond E (n+1) b (Function.update v n x) (Function.update w n y) := by
  let v' := Function.update v n x
  let I := {p : Test // Bound E (n+1) p ∧ holds E b p v'}
  let tests : I → Test := fun p => side (!b) p.val
  have hf : ∀ F : Finset I, ∃ y : M, ∀ p ∈ F, (tests p).eval E (Function.update w n y) := by
    intro F
    obtain ⟨q, hq⟩ := finite_conj (E := E) (fun p : I => p.val) F
    have bd : Bound E (n+1) q := by
      intro c v₁ v₂ he
      rw [hq, hq]
      exact ⟨fun u p hp => (p.property.1 c _ _ he).mp (u p hp),
        fun u p hp => (p.property.1 c _ _ he).mpr (u p hp)⟩
    have hh : holds E b (.ex n q) v := by
      rw [holds_ex]
      exact ⟨x,(hq b v').mpr (fun p _ => p.property.2)⟩
    obtain ⟨y, hy⟩ := (holds_ex _ _ _ _).mp ((h _ bd.bind).mp hh)
    exact ⟨y,(hq _ _).mp hy⟩
  obtain ⟨y, hy⟩ := sat tests (fun _ => w) (fun _ => n) hf
  refine ⟨y, ?_⟩
  intro p hp
  constructor
  · intro ht
    exact hy ⟨p,hp,ht⟩
  · intro ht
    by_contra he
    have hn : holds E (!b) (neg p) (Function.update w n y) :=
      hy ⟨neg p,hp.negate,(holds_neg _ _ _).mpr he⟩
    exact (holds_neg _ _ _).mp hn ht


variable [Nonempty M]

def tuple (proj : M × M → M) : List (M × M) → ℕ → M
  | [] => fun _ => Classical.choice (inferInstance : Nonempty M)
  | a::l => Function.update (tuple proj l) l.length (proj a)

/-- Each pair in the list occupies the same position in the two tuples. -/
theorem position {l : List (M × M)} {x y : M} (h : (x,y) ∈ l) :
    ∃ i, i < l.length ∧ tuple Prod.fst l i = x ∧ tuple Prod.snd l i = y := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    rcases List.mem_cons.mp h with e | he
    · subst p
      exact ⟨l.length, Nat.lt_succ_self _, by simp [tuple], by simp [tuple]⟩
    · obtain ⟨i,hi,hx,hy⟩ := ih he
      refine ⟨i, Nat.lt_succ_of_lt hi, ?_, ?_⟩
      · rw [tuple, Function.update_of_ne hi.ne, hx]
      · rw [tuple, Function.update_of_ne hi.ne, hy]

end Partial

variable {M : Type} [Nonempty M] {E : ℕ → ℕ → M → M → Prop}
  {l : List (M × M)}

def Partial (E : ℕ → ℕ → M → M → Prop) (l : List (M × M)) : Prop :=
  Partial.Correspond E l.length false (Partial.tuple Prod.fst l) (Partial.tuple Prod.snd l)

namespace Partial

theorem nil (h : Ramsey.Ambiguous E) : Partial E [] := by
  intro p hp
  constructor
  · intro h'
    apply (h p).mp
    intro v
    exact (hp false _ v (fun i hi => (Nat.not_lt_zero _ hi).elim)).mp h'
  · intro h'
    apply (h p).mpr
    intro v
    exact (hp true _ v (fun i hi => (Nat.not_lt_zero _ hi).elim)).mp h'

theorem forth (h : Partial E l) (sat : Saturated E) (x : M) :
    ∃ y : M, Partial E ((x,y)::l) := by
  exact transfer (v := tuple Prod.fst l) (w := tuple Prod.snd l)
    (b := false) (n := l.length) h sat x

theorem back (h : Partial E l) (sat : Saturated E) (y : M) :
    ∃ x : M, Partial E ((x,y)::l) := by
  have ht : Correspond E l.length true (tuple Prod.snd l) (tuple Prod.fst l) :=
    fun p hp => (h p hp).symm
  obtain ⟨x, hx⟩ := transfer ht sat y
  exact ⟨x, fun p hp => (hx p hp).symm⟩

theorem eq_iff (h : Partial E l) {x y z w : M}
    (h₁ : (x,y) ∈ l) (h₂ : (z,w) ∈ l) : x = z ↔ y = w := by
  obtain ⟨a,ha,hx,hy⟩ := position h₁
  obtain ⟨c,hc,hz,hw⟩ := position h₂
  have bd : Bound E l.length (.eq a c) := by
    intro b v u hv
    cases b <;> change (v a = v c ↔ u a = u c) <;> rw [hv a ha, hv c hc]
  rw [← hx, ← hy, ← hz, ← hw]
  exact h _ bd

theorem mem_iff (h : Partial E l) {x y z w : M}
    (h₁ : (x,y) ∈ l) (h₂ : (z,w) ∈ l) (i j : ℕ) : E i j x z ↔ E (i+1) (j+1) y w := by
  obtain ⟨a,ha,hx,hy⟩ := position h₁
  obtain ⟨c,hc,hz,hw⟩ := position h₂
  have bd : Bound E l.length (.rel i j a c) := by
    intro b v u hv
    cases b <;> simp only [holds,side,Test.shift,Test.eval, Bool.false_eq_true,
      if_false,if_true,hv a ha,hv c hc]
  rw [← hx, ← hy, ← hz, ← hw]
  exact h _ bd

end Partial
end Direct

