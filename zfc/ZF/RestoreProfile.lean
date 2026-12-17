import ZF.Restore

/-!
# Cofinite lists and their intrinsic ranks

The coordinate of a retained label is its position in the list. We
compute this position by incrementing at each retained positive label.
All recursion is internal. In particular an internal cofinite list can
have externally infinitely many omissions.
-/
namespace ZF.Restore
open Stage Tower Orbit
variable {M : Type} (s : Str M)

def Omega (N : M) := ∀ i, s.mem i N ↔ Num s i

def Full (N I a : M) := Tower.Sub s I N ∧
  (∀ i, Up s a i → s.mem i I) ∧ (∀ i, Succ s s.zero i → s.mem i I) ∧
  ∃ k, Num s k ∧ ∀ i, Num s i → s.mem k i → s.mem i I

/-- Removing a single open interval from a list. -/
def Cut (J a b I : M) :=
  ∀ i, s.mem i I ↔ s.mem i J ∧ ¬ (s.mem a i ∧ s.mem i b)

def Count (I i x y : M) := ∃ j, Succ s i j ∧
    ((s.mem j I ∧ Succ s x y) ∨ (¬ s.mem j I ∧ y = x))

def Counts (I P : M) := Iterates s s.zero (Count s I) P
def countQ : Relation 4 (fun {_} t v => Count t (v 3) (v 0) (v 1) (v 2)) := by reify_fo

def View (W K I a X A : M) := ∃ P U F n, Counts s I P ∧ Region s W P U ∧
  Graph s K U F ∧ Graph s P a n ∧ value s F n X A

variable {s} {N I J P Q a b i j n m W K G A S X Y B C R : M}

lemma full (h : Models s) (om : Omega s N) (na : Num s a) : Full s N N a := by
  refine ⟨fun _ e => e,?_,fun i si => (om i).mpr (succNum h (numZero s) si),
    s.zero,numZero s,fun _ ni _ => (om _).mpr ni⟩
  rintro i (rfl|ia)
  · exact (om _).mpr na
  · exact (om _).mpr (Ray.numLt h na ia)

lemma cut (h : Models s) (J a b : M) : ∃ I, Cut s J a b I := by
  unfold Cut
  separate_fo h

lemma cutFull (h : Models s) (fj : Full s N J b) (ab : Usable s a b)
    (ci : Cut s J a b I) : Full s N I a := by
  obtain ⟨na,nb,lt,ok⟩ := ab
  obtain ⟨k,nk,big⟩ := fj.2.2.2
  obtain ⟨l,nl,kl,bl⟩ := Ray.Extend.larger h nk nb
  refine ⟨fun _ e => fj.1 _ ((ci _).mp e).1,?_,?_,l,nl,?_⟩
  · intro x xa
    have xb : s.mem x b := by
      rcases xa with rfl|xa
      · exact lt
      · exact (numGood h nb).1 _ _ lt xa
    exact (ci _).mpr ⟨fj.2.1 _ (.inr xb),
      fun e => h.mem_irrefl _ (strip (numGood h na).1 xa e.1)⟩
  · intro x sx
    refine (ci _).mpr ⟨fj.2.2.1 _ sx,?_⟩
    rintro ⟨ax,xb⟩
    rcases (sx _).mp ax with az|rfl
    · exact h.empty _ az
    · obtain rfl := succEq h sx (ok.resolve_left (fun e => e rfl))
      exact h.mem_irrefl _ xb
  · intro x nx lx
    exact (ci _).mpr ⟨big _ nx ((numGood h nx).1 _ _ lx kl),
      fun e => h.mem_irrefl _ ((numGood h nx).1 _ _ ((numGood h nx).1 _ _ lx bl) e.2)⟩

lemma cutSame (h : Models s) (nb : Num s b) (sc : Succ s a b)
    (c : Cut s N a b I) : I = N := by
  apply h.ext
  intro x
  refine (c _).trans ⟨And.left,fun hx => ⟨hx,?_⟩⟩
  rintro ⟨ax,xb⟩
  exact h.mem_irrefl _ (strip (numGood h (Ray.numLt h nb (succMem sc))).1 ((sc _).mp xb).symm ax)

lemma counts (h : Models s) (I : M) : ∃ P, Counts s I P := by
  have ht (i x : M) : ∃! y, Count s I i x y := by
    obtain ⟨j,sj⟩ := h.adjoin i i
    by_cases hj : s.mem j I
    · obtain ⟨y,sy⟩ := h.adjoin x x
      refine ⟨y,⟨j,sj,.inl ⟨hj,sy⟩⟩,?_⟩
      rintro z ⟨k,sk,alt⟩
      obtain rfl := succEq h sj sk
      rcases alt with ⟨_,sz⟩|⟨e,_⟩
      · exact succEq h sz sy
      · exact (e hj).elim
    · refine ⟨x,⟨j,sj,.inr ⟨hj,rfl⟩⟩,?_⟩
      rintro z ⟨k,sk,alt⟩
      obtain rfl := succEq h sj sk
      exact (alt.resolve_left (fun e => hj e.1)).2
  exact iterate h s.zero countQ (fun _ => I) (fun i _ => ht i)

lemma count_step (h : Models s) (cp : Counts s I P) (ni : Num s i) (sj : Succ s i j)
    (e : Graph s P i n) (f : Graph s P j m) :
    (s.mem j I ∧ Succ s n m) ∨ (¬ s.mem j I ∧ m = n) := by
  obtain ⟨k,sk,alt⟩ := (cp.2.2.2 _ _ _ _ ni sj e).mp f
  obtain rfl := succEq h sj sk
  exact alt

lemma count_num (h : Models s) (cp : Counts s I P) (na : Num s a) (ga : Graph s P a n) :
    Num s n := by
  obtain ⟨T,hT⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ x, s.mem x Z ↔ s.mem x T ∧
    ∀ y, Graph s P x y → Num s y := by separate_fo h
  suffices hz : s.mem a Z from ((hZ _).mp hz).2 _ ga
  apply na
  refine ⟨(hZ _).mpr ⟨(hT _).mpr (numZero s),?_⟩,?_⟩
  · intro y e
    obtain rfl := (cp.2.2.1 _).mp e
    exact numZero s
  · intro i hi
    obtain ⟨it,ih⟩ := (hZ _).mp hi
    have ni := (hT _).mp it
    obtain ⟨j,sj⟩ := h.adjoin i i
    obtain ⟨y,hy⟩ := cp.2.1 i ni
    have gy := (hy _).mpr rfl
    refine ⟨j,(hZ _).mpr ⟨(hT _).mpr (succNum h ni sj),?_⟩,sj⟩
    intro z gz
    rcases count_step h cp ni sj gy gz with ⟨_,sz⟩|⟨_,rfl⟩
    · exact succNum h (ih _ gy) sz
    · exact ih _ gy

lemma profile (h : Models s) (om : Omega s N) (cp : Counts s I P) : Profile s N P := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    obtain ⟨i,y,ni,rfl⟩ := cp.1 t ht
    exact ⟨i,y,rfl,(om _).mpr ni,(om _).mpr (count_num h cp ni ht)⟩
  · intro i hi
    have ni := (om _).mp hi
    obtain ⟨y,hy⟩ := cp.2.1 i ni
    exact ⟨y,(om _).mpr (count_num h cp ni ((hy _).mpr rfl)),(hy _).mpr rfl⟩
  · intro i y z iy iz
    obtain ⟨_,_,ni,e⟩ := cp.1 _ iy
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨w,hw⟩ := cp.2.1 _ ni
    exact ((hw _).mp iy).trans ((hw _).mp iz).symm

lemma countsEq (h : Models s) (cp : Counts s I P) (cq : Counts s I Q) : P = Q := by
  obtain ⟨T,hT⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ i, s.mem i Z ↔ s.mem i T ∧
      ∀ y, Graph s P i y ↔ Graph s Q i y := by separate_fo h
  have ind : Ind s Z := by
    refine ⟨(hZ _).mpr ⟨(hT _).mpr (numZero s),fun _ =>
      (cp.2.2.1 _).trans (cq.2.2.1 _).symm⟩,?_⟩
    intro i hi
    obtain ⟨it,ih⟩ := (hZ _).mp hi
    have ni := (hT _).mp it
    obtain ⟨j,sj⟩ := h.adjoin i i
    obtain ⟨y,hy⟩ := cp.2.1 i ni
    have gy := (hy _).mpr rfl
    exact ⟨j,(hZ _).mpr ⟨(hT _).mpr (succNum h ni sj),fun _ =>
      (cp.2.2.2 _ _ _ _ ni sj gy).trans
        (cq.2.2.2 _ _ _ _ ni sj ((ih _).mp gy)).symm⟩,sj⟩
  apply h.ext
  intro t
  constructor
  · intro ht
    obtain ⟨i,_,ni,rfl⟩ := cp.1 _ ht
    exact (((hZ _).mp (ni Z ind)).2 _).mp ht
  · intro ht
    obtain ⟨i,_,ni,rfl⟩ := cq.1 _ ht
    exact (((hZ _).mp (ni Z ind)).2 _).mpr ht

lemma consecutive (h : Models s) (cp : Counts s I P) (nb : Num s b) (ab : s.mem a b)
    (hb : s.mem b I) (gap : ∀ x, s.mem a x → s.mem x b → ¬ s.mem x I)
    (an : Graph s P a n) (bm : Graph s P b m) : Succ s n m := by
  obtain ⟨T,hT⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ x, s.mem x Z ↔ s.mem x T ∧
      (Up s x a → s.mem x b → Graph s P x n) := by separate_fo h
  have ind : Ind s Z := by
    refine ⟨(hZ _).mpr ⟨(hT _).mpr (numZero s),?_⟩,?_⟩
    · rintro (rfl|e) _
      · exact an
      · exact (h.empty _ e).elim
    · intro i hi
      obtain ⟨it,ih⟩ := (hZ _).mp hi
      have ni := (hT _).mp it
      obtain ⟨j,sj⟩ := h.adjoin i i
      refine ⟨j,(hZ _).mpr ⟨(hT _).mpr (succNum h ni sj),?_⟩,sj⟩
      rintro (rfl|aj) jb
      · exact an
      have pin := ih ((sj _).mp aj).symm ((numGood h nb).1 _ _ jb (succMem sj))
      exact (cp.2.2.2 _ _ _ _ ni sj pin).mpr ⟨j,sj,.inr ⟨gap _ aj jb,rfl⟩⟩
  rcases Ray.splitNum h nb with rfl|⟨k,nk,sk⟩
  · exact (h.empty _ ab).elim
  have kn := ((hZ _).mp (nk _ ind)).2 ((sk _).mp ab).symm (succMem sk)
  exact ((count_step h cp nk sk kn bm).resolve_right (fun e => e.1 hb)).2

end ZF.Restore
