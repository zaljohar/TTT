import ZF.RadiusPath

/-! Arithmetic for comparing internal profile cutoffs. -/
namespace ZF.Ray
open Stage
variable {M : Type} (s : Str M)

def Inc (_i a b : M) := Succ s a b
def Plus (a n b : M) := ∃ f, Iterates s a (Inc s) f ∧ Graph s f n b
def incQ : Relation 3 (fun {_} t v => Inc t (v 0) (v 1) (v 2)) := by reify_fo

variable {s} {a b c d i j k n m t u : M}

theorem leTrans (h : Models s) (nc : Num s c) (ab : Up s b a) (bc : Up s c b) :
    Up s c a := by
  rcases ab with rfl|ab
  · exact bc
  rcases bc with rfl|bc
  · exact .inr ab
  · exact .inr ((numGood h nc).1 _ _ bc ab)

theorem succOrder (h : Models s) (nb : Num s b) (ac : Succ s a c) (bd : Succ s b d) :
    Up s d c ↔ Up s b a := by
  constructor
  · intro cd
    exact ((bd _).mp (strip (numGood h (succNum h nb bd)).1 cd (succMem ac))).symm
  · rintro (rfl|ab)
    · exact .inl (succEq h ac bd)
    · exact .inr (promote bd ((numGood h nb).2.2.1 _ _ ab ac))

theorem plusZero (h : Models s) (a : M) : Plus s a s.zero a := by
  obtain ⟨f,hf⟩ : ∃ f, Iterates s a (Inc s) f := by
    apply iterate h a incQ (fun _ => s.zero)
    intro _ _ x
    obtain ⟨y,hy⟩ := h.adjoin x x
    exact ⟨y,hy,fun _ e => succEq h e hy⟩
  exact ⟨f,hf,(hf.2.2.1 _).mpr rfl⟩

theorem Plus.zero (p : Plus s a s.zero b) : b = a := by
  obtain ⟨_,it,hb⟩ := p
  exact (it.2.2.1 _).mp hb

theorem Plus.raise (p : Plus s a i b) (ni : Num s i) (sj : Succ s i j) (sc : Succ s b c) :
    Plus s a j c := by
  obtain ⟨f,it,hb⟩ := p
  exact ⟨f,it,(it.2.2.2 _ _ _ _ ni sj hb).mpr sc⟩

theorem Plus.prev (p : Plus s a j c) (ni : Num s i) (sj : Succ s i j) :
    ∃ b, Plus s a i b ∧ Succ s b c := by
  obtain ⟨f,it,hc⟩ := p
  obtain ⟨b,hb⟩ := it.2.1 _ ni
  have gb := (hb _).mpr rfl
  exact ⟨b,⟨f,it,gb⟩,(it.2.2.2 _ _ _ _ ni sj gb).mp hc⟩

theorem plusFacts (h : Models s) (na : Num s a) (nn : Num s n) :
    ∃ b, Num s b ∧ Plus s a n b ∧ ∀ c, Plus s a n c → c = b := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ i, s.mem i Z ↔ s.mem i N ∧
      ∃ b, Num s b ∧ Plus s a i b ∧ ∀ c, Plus s a i c → c = b := by separate_fo h
  suffices s.mem n Z from ((hZ _).mp this).2
  apply nn
  refine ⟨(hZ _).mpr ⟨(hN _).mpr (numZero s),?_⟩,?_⟩
  · exact ⟨a,na,plusZero h a,fun _ e => e.zero⟩
  intro i hi
  obtain ⟨im,ih⟩ := (hZ _).mp hi
  have ni := (hN _).mp im
  obtain ⟨j,sj⟩ := h.adjoin i i
  refine ⟨j,(hZ _).mpr ⟨(hN _).mpr (succNum h ni sj),?_⟩,sj⟩
  obtain ⟨b,nb,p,hb⟩ := ih
  obtain ⟨c,sc⟩ := h.adjoin b b
  refine ⟨c,succNum h nb sc,p.raise ni sj sc,?_⟩
  intro d hd
  obtain ⟨e,he,se⟩ := hd.prev ni sj
  obtain rfl := hb _ he
  exact succEq h se sc

theorem Plus.num (p : Plus s a n b) (h : Models s) (na : Num s a) (nn : Num s n) :
    Num s b := by
  obtain ⟨_,nb,_,un⟩ := plusFacts h na nn
  exact (un b p).symm ▸ nb

theorem Plus.unique (p : Plus s a n b) (h : Models s) (na : Num s a) (nn : Num s n)
    (q : Plus s a n c) : b=c := by
  obtain ⟨_,_,_,un⟩ := plusFacts h na nn
  exact (un _ p).trans (un _ q).symm

theorem Plus.leftSucc (p : Plus s a n b) (h : Models s) (nn : Num s n)
    (sc : Succ s a c) (sd : Succ s b d) : Plus s c n d := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ i, s.mem i Z ↔ s.mem i N ∧
      ∀ x y, Plus s a i x → Succ s x y → Plus s c i y := by separate_fo h
  suffices s.mem n Z from ((hZ _).mp this).2 b d p sd
  apply nn
  refine ⟨(hZ _).mpr ⟨(hN _).mpr (numZero s),?_⟩,?_⟩
  · intro x y e sy
    obtain rfl := e.zero
    obtain rfl := succEq h sc sy
    exact plusZero h _
  intro i hi
  obtain ⟨im,ih⟩ := (hZ _).mp hi
  have ni := (hN _).mp im
  obtain ⟨j,sj⟩ := h.adjoin i i
  refine ⟨j,(hZ _).mpr ⟨(hN _).mpr (succNum h ni sj),?_⟩,sj⟩
  intro x y e sy
  obtain ⟨u,hu,su⟩ := e.prev ni sj
  exact (ih _ _ hu su).raise ni sj sy

theorem plusLeftZero (h : Models s) (nn : Num s n) : Plus s s.zero n n := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ i, s.mem i Z ↔ s.mem i N ∧
      Plus s s.zero i i := by separate_fo h
  suffices s.mem n Z from ((hZ _).mp this).2
  apply nn
  refine ⟨(hZ _).mpr ⟨(hN _).mpr (numZero s),?_⟩,?_⟩
  · exact plusZero h _
  intro i hi
  obtain ⟨im,ih⟩ := (hZ _).mp hi
  have ni := (hN _).mp im
  obtain ⟨j,sj⟩ := h.adjoin i i
  refine ⟨j,(hZ _).mpr ⟨(hN _).mpr (succNum h ni sj),?_⟩,sj⟩
  exact ih.raise ni sj sj

theorem Plus.ord (p : Plus s a n c) (h : Models s) (nb : Num s b) (nn : Num s n)
    (q : Plus s b n d) : Up s d c ↔ Up s b a := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ i, s.mem i Z ↔ s.mem i N ∧
      ∀ x y, Plus s a i x → Plus s b i y → (Up s y x ↔ Up s b a) := by separate_fo h
  suffices s.mem n Z from ((hZ _).mp this).2 c d p q
  apply nn
  refine ⟨(hZ _).mpr ⟨(hN _).mpr (numZero s),?_⟩,?_⟩
  · intro x y e r
    rw [e.zero,r.zero]
  intro i hi
  obtain ⟨im,ih⟩ := (hZ _).mp hi
  have ni := (hN _).mp im
  obtain ⟨j,sj⟩ := h.adjoin i i
  refine ⟨j,(hZ _).mpr ⟨(hN _).mpr (succNum h ni sj),?_⟩,sj⟩
  intro x y e r
  obtain ⟨u,hu,su⟩ := e.prev ni sj
  obtain ⟨v,hv,sv⟩ := r.prev ni sj
  exact (succOrder h (hv.num h nb ni) su sv).trans (ih _ _ hu hv)

theorem Plus.swap (p : Plus s a n b) (h : Models s) (nn : Num s n) (nm : Num s m)
    (q : Plus s a m c) (r : Plus s c n d) : Plus s b m d := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ i, s.mem i Z ↔ s.mem i N ∧
      ∀ x y, Plus s a i x → Plus s c i y → Plus s x m y := by separate_fo h
  suffices s.mem n Z from ((hZ _).mp this).2 b d p r
  apply nn
  refine ⟨(hZ _).mpr ⟨(hN _).mpr (numZero s),?_⟩,?_⟩
  · intro x y e r'
    rw [e.zero,r'.zero]
    exact q
  intro i hi
  obtain ⟨im,ih⟩ := (hZ _).mp hi
  have ni := (hN _).mp im
  obtain ⟨j,sj⟩ := h.adjoin i i
  refine ⟨j,(hZ _).mpr ⟨(hN _).mpr (succNum h ni sj),?_⟩,sj⟩
  intro x y e r'
  obtain ⟨u,hu,su⟩ := e.prev ni sj
  obtain ⟨v,hv,sv⟩ := r'.prev ni sj
  exact (ih _ _ hu hv).leftSucc h nm su sv

theorem Plus.comm (p : Plus s a n b) (h : Models s) (na : Num s a) (nn : Num s n) :
    Plus s n a b :=
  (plusLeftZero h nn).swap h nn na (plusLeftZero h na) p

end ZF.Ray
