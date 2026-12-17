import ZF.Ultra

/-!
# Finite vectors of tests on increasing tuples

All tuples, test sets, and colourings are objects of the ambient model.
Finiteness is closure under adjoining one element, with the induction
family bounded by the power set of the designated finite set.
-/
namespace ZF.Ramsey
open Stage Ultra TreeRec
variable {M : Type} (s : Str M)

def Finite (F : M) :=
  ∀ I, s.mem s.zero I →
    (∀ X p Y, s.mem X I → Sub s X F → s.mem p F →
      (∀ z, s.mem z Y ↔ s.mem z X ∨ z = p) → s.mem Y I) →
    s.mem F I

def Tuple (N n t : M) :=
  (∀ z, s.mem z t → ∃ i x, s.mem i n ∧ s.mem x N ∧ z = s.pair i x) ∧
  (∀ i, s.mem i n → ∃ x, Graph s t i x) ∧
  (∀ i x y, Graph s t i x → Graph s t i y → x = y) ∧
  (∀ i j x y, Graph s t i x → Graph s t j y → s.mem i j → s.mem x y)

def Append (n t k v : M) := ∀ z, s.mem z v ↔ s.mem z t ∨ z = s.pair n k
def Beyond (t k : M) := ∀ i x, Graph s t i x → s.mem x k

/-- Remove the first position and include the fresh value at the last
position. For empty tuples the relation is vacuous. -/
def Slide (n t k u : M) :=
  Beyond s t k ∧ (∀ i x, Graph s u i x → Up s k x) ∧
  (∀ i j x, s.mem i n → Succ s i j →
    (Graph s u i x ↔ Graph s t j x ∨ (j = n ∧ x = k)))

def Same (F C t u : M) :=
  ∀ p, s.mem p F → (Graph s C t p ↔ Graph s C u p)

def Bit (n t C k p : M) :=
  ∃ v, Append s n t k v ∧ Graph s C v p

def Majority (N U n t C p : M) :=
  ∃ A, s.mem A U ∧ ∀ k, s.mem k A ↔ s.mem k N ∧ Bit s n t C k p

def Limit (N U n F C D : M) :=
  ∀ t p, Tuple s N n t → s.mem p F → (Graph s D t p ↔ Majority s N U n t C p)

def Approx (U n F C D t : M) :=
  ∃ A, s.mem A U ∧ ∀ k p, s.mem k A → s.mem p F →
    (Graph s D t p ↔ Bit s n t C k p)

def Recurrent (N U F n : M) := ∀ C, ∃ t A, Tuple s N n t ∧ s.mem A U ∧
  ∀ k, s.mem k A → ∃ u, Tuple s N n u ∧ Slide s n t k u ∧ Same s F C t u

variable {s} {N U n m F C D t k v u l w : M}

theorem Tuple.entry (h : Models s) (ht : Tuple s N n t) {i x : M} (e : Graph s t i x) :
    s.mem i n ∧ s.mem x N := by
  obtain ⟨a,b,ha,hb,eq⟩ := ht.1 _ e
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact ⟨ha,hb⟩

theorem Append.entry (h : Models s) (a : Append s n t k v) (i x : M) :
    Graph s v i x ↔ Graph s t i x ∨ (i = n ∧ x = k) :=
  (a _).trans (or_congr Iff.rfl h.pair_inj)

theorem Tuple.append (h : Models s) (hn : Num s n) (sn : Succ s n m)
    (ht : Tuple s N n t) (hk : s.mem k N) (bk : Beyond s t k)
    (a : Append s n t k v) : Tuple s N m v := by
  have old {i x} (e : Graph s t i x) := (Tuple.entry h ht e).1
  have ne {x} (e : Graph s t n x) : False := h.mem_irrefl _ (old e)
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    rcases (a z).mp hz with e|e
    · obtain ⟨i,x,hi,hx,eq⟩ := ht.1 _ e
      exact ⟨i,x,(sn _).mpr (.inl hi),hx,eq⟩
    · exact ⟨n,k,succMem sn,hk,e⟩
  · intro i hi
    rcases (sn _).mp hi with hi|rfl
    · obtain ⟨x,hx⟩ := ht.2.1 i hi
      exact ⟨x,(a _).mpr (.inl hx)⟩
    · exact ⟨k,(a _).mpr (.inr rfl)⟩
  · intro i x y ex ey
    rcases (Append.entry h a _ _).mp ex with e|⟨ei,exk⟩ <;>
      rcases (Append.entry h a _ _).mp ey with f|⟨fi,eyk⟩
    · exact ht.2.2.1 _ _ _ e f
    · exact (ne (fi ▸ e)).elim
    · exact (ne (ei ▸ f)).elim
    · exact exk.trans eyk.symm
  · intro i j x y ex ey ij
    rcases (Append.entry h a _ _).mp ex with e|⟨rfl,rfl⟩ <;>
      rcases (Append.entry h a _ _).mp ey with f|⟨rfl,rfl⟩
    · exact ht.2.2.2 _ _ _ _ e f ij
    · exact bk _ _ e
    · exact (h.mem_irrefl _ ((numGood h hn).1 _ _ (old f) ij)).elim
    · exact (h.mem_irrefl _ ij).elim

theorem Slide.append (h : Models s) (hn : Num s n) (sn : Succ s n m)
    (ht : Tuple s N n t) (hu : Tuple s N n u) (sl : Slide s n t k u)
    (a : Append s n t k v) (b : Append s n u l w) (nl : Num s l)
    (kl : s.mem k l) : Slide s m v l w := by
  refine ⟨?_,?_,?_⟩
  · intro i x e
    rcases (Append.entry h a _ _).mp e with e|⟨_,rfl⟩
    · exact (numGood h nl).1 _ _ kl (sl.1 i x e)
    · exact kl
  · intro i x e
    rcases (Append.entry h b _ _).mp e with e|⟨_,rfl⟩
    · rcases sl.2.1 _ _ e with eq|lt
      · exact .inr (eq.symm ▸ kl)
      · exact .inr ((numGood h nl).1 _ _ kl lt)
    · exact .inl rfl
  · intro i j x hi ij
    rw [Append.entry h b, Append.entry h a]
    rcases (sn i).mp hi with hi|ie
    · have ine : i ≠ n := fun e => h.mem_irrefl n (e ▸ hi)
      have jne : j ≠ m := by
        rintro rfl
        exact ine (succInj h ij sn)
      simp [ine,jne,sl.2.2 i j x hi ij]
    · subst i
      have e := succEq h ij sn
      subst j
      have nu : ¬ Graph s u n x := fun e => h.mem_irrefl _ (Tuple.entry h hu e).1
      have mn : m ≠ n := fun e => h.mem_irrefl _ (e ▸ succMem sn)
      have nt : ¬ Graph s t m x := fun e =>
        h.mem_irrefl _ ((numGood h hn).1 _ _ (Tuple.entry h ht e).1 (succMem sn))
      simp [nu,mn,nt]

end ZF.Ramsey
