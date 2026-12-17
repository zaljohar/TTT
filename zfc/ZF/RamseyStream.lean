import ZF.Ramsey

/-! Extending an internally finite tuple to a strictly increasing map on
all the natural numbers and forming its one-place tail. -/
namespace ZF.Ramsey
open Stage Ultra TreeRec
variable {M : Type} (s : Str M)

def Follow (m v i x y : M) :=
  ∃ j, Succ s i j ∧ ((s.mem j m ∧ Graph s v j y) ∨ (¬ s.mem j m ∧ Succ s x y))

def Prefix (n t f : M) := ∀ i x, s.mem i n → (Graph s t i x ↔ Graph s f i x)
def Follows (N f g : M) := ∀ i j x, s.mem i N → Succ s i j →
  (Graph s g i x ↔ Graph s f j x)

def followQ : Relation 5 (fun {_} r w => Follow r (w 3) (w 4) (w 0) (w 1) (w 2)) := by
  reify_fo

def Grows (N m v f i : M) :=
  ∀ x, Graph s f i x → s.mem x N ∧ (s.mem i m → Graph s v i x) ∧
    ∀ j z, s.mem j i → Graph s f j z → s.mem z x

variable {s} {N m n v f t a i x : M}

theorem lower (h : Models s) (onat : Omega s N) (nm : Num s m) : Sub s m N := by
  obtain ⟨I,hI⟩ : ∃ I, ∀ i, s.mem i I ↔ s.mem i N ∧ Sub s i N := by separate_fo h
  have ind : Ind s I := by
    refine ⟨(hI _).mpr ⟨(onat _).mpr (numZero s),fun z e => (h.empty z e).elim⟩,?_⟩
    intro i hi
    obtain ⟨ni,si⟩ := (hI _).mp hi
    obtain ⟨j,sj⟩ := h.adjoin i i
    exact ⟨j,(hI _).mpr ⟨(onat _).mpr (succNum h ((onat _).mp ni) sj),
      fun z hz => ((sj _).mp hz).elim (si _) (fun eq => eq.symm ▸ ni)⟩,sj⟩
  exact ((hI _).mp (nm I ind)).2

theorem sequence (h : Models s) (hv : Tuple s N m v) (a : M) :
    ∃ f, Iterates s a (Follow s m v) f := by
  have total (i) (_ : Num s i) (x) : ∃! y, Follow s m v i x y := by
    obtain ⟨j,sj⟩ := h.adjoin i i
    by_cases inside : s.mem j m
    · obtain ⟨y,hy⟩ := hv.2.1 _ inside
      refine ⟨y,⟨j,sj,.inl ⟨inside,hy⟩⟩,?_⟩
      rintro z ⟨k,sk,hz⟩
      obtain rfl := succEq h sj sk
      exact hv.2.2.1 _ _ _ (hz.resolve_right (fun e => e.1 inside)).2 hy
    · obtain ⟨y,hy⟩ := h.adjoin x x
      refine ⟨y,⟨j,sj,.inr ⟨inside,hy⟩⟩,?_⟩
      rintro z ⟨k,sk,hz⟩
      obtain rfl := succEq h sj sk
      exact succEq h (hz.resolve_left (fun e => inside e.1)).2 hy
  let w : Nat → M | 3 => m | _ => v
  exact iterate h a followQ w total

theorem grows (h : Models s) (onat : Omega s N) (nm : Num s m)
    (hv : Tuple s N m v) (ha : Graph s v s.zero a) (it : Iterates s a (Follow s m v) f)
    (ni : Num s i) : Grows s N m v f i := by
  obtain ⟨I,hI⟩ : ∃ I, ∀ i, s.mem i I ↔ s.mem i N ∧ Grows s N m v f i := by
    separate_fo h
  have ind : Ind s I := by
    refine ⟨(hI _).mpr ⟨(onat _).mpr (numZero s),?_⟩,?_⟩
    · intro x ex
      obtain rfl := (it.2.2.1 x).mp ex
      exact ⟨(Tuple.entry h hv ha).2,fun _ => ha,fun j _ e => (h.empty j e).elim⟩
    intro j hj
    obtain ⟨nj,ih⟩ := (hI _).mp hj
    have numj := (onat _).mp nj
    obtain ⟨k,sk⟩ := h.adjoin j j
    refine ⟨k,(hI _).mpr ⟨(onat _).mpr (succNum h numj sk),?_⟩,sk⟩
    intro y ey
    obtain ⟨x,hx⟩ := it.2.1 j numj
    have ex := (hx x).mpr rfl
    obtain ⟨xn,vx,lt⟩ := ih x ex
    obtain ⟨l,sl,step⟩ := (it.2.2.2 j k x y numj sk ex).mp ey
    have eq := succEq h sl sk
    subst l
    have grow : s.mem y N ∧ (s.mem k m → Graph s v k y) ∧ s.mem x y := by
      rcases step with ⟨km,vy⟩|⟨kn,sy⟩
      · have jm := (numGood h nm).1 _ _ km (succMem sk)
        exact ⟨(Tuple.entry h hv vy).2,fun _ => vy,hv.2.2.2 _ _ _ _ (vx jm) vy (succMem sk)⟩
      · exact ⟨(onat _).mpr (succNum h ((onat _).mp xn) sy),fun e => (kn e).elim,succMem sy⟩
    refine ⟨grow.1,grow.2.1,fun p z hp ez => ?_⟩
    rcases (sk _).mp hp with pj|pj
    · exact (numGood h ((onat _).mp grow.1)).1 _ _ grow.2.2 (lt _ _ pj ez)
    · subst p
      exact ((hx z).mp ez).symm ▸ grow.2.2
  exact ((hI _).mp (ni I ind)).2

theorem extend (h : Models s) (onat : Omega s N) (hn : Num s n) (sn : Succ s n m)
    (hv : Tuple s N m v) : ∃ f, Tuple s N N f ∧ Prefix s m v f := by
  have nm := succNum h hn sn
  obtain ⟨a,ha⟩ := hv.2.1 _ (promote sn (numGood h hn).2.1)
  obtain ⟨f,it⟩ := sequence h hv a
  have grow := fun {i} (ni : Num s i) => grows h onat nm hv ha it ni
  have num {i x} (e : Graph s f i x) : Num s i := by
    obtain ⟨j,y,nj,eq⟩ := it.1 _ e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact nj
  refine ⟨f,⟨?_,?_,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨i,x,ni,rfl⟩ := it.1 _ hz
    exact ⟨i,x,(onat _).mpr ni,(grow ni x hz).1,rfl⟩
  · intro i hi
    obtain ⟨x,hx⟩ := it.2.1 i ((onat _).mp hi)
    exact ⟨x,(hx _).mpr rfl⟩
  · intro i x y ex ey
    obtain ⟨z,hz⟩ := it.2.1 i (num ex)
    exact ((hz x).mp ex).trans ((hz y).mp ey).symm
  · intro i j x y ex ey ij
    exact (grow (num ey) _ ey).2.2 _ _ ij ex
  · intro i x hi
    have ni := (onat _).mp (lower h onat nm _ hi)
    refine ⟨?_,fun e => (grow ni _ e).2.1 hi⟩
    intro ev
    obtain ⟨y,hy⟩ := it.2.1 i ni
    exact (hy _).mpr (hv.2.2.1 _ _ _ ev ((grow ni _ ((hy y).mpr rfl)).2.1 hi))

end ZF.Ramsey
