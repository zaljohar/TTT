import ZF.RadiusSigma

namespace ZF.Ray
open Stage
variable {M : Type} {s : Str M}
  {r N L C D J W E σ P p x y z i k l d n m u v : M}

def sigmaQ : Relation 5 (fun {_} t v => SigmaStep t (v 3) (v 4) (v 0) (v 1) (v 2)) :=
  by reify_fo

theorem upEntry (h : Models s) (us : UpIso s W E σ) (xy : Graph s σ x y) :
    s.mem x W ∧ s.mem y W := by
  obtain ⟨_,_,e,hx,hy⟩ := us.1 _ xy
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  exact ⟨hx,hy⟩

theorem advance (h : Models s) (us : UpIso s W E σ) (x : M) (nn : Num s n) :
    ∃ y, Advance s W σ n x y := by
  obtain ⟨f,it⟩ : ∃ f, Iterates s x (SigmaStep s W σ) f := by
    apply iterate h x sigmaQ (fun i => if i=3 then W else σ)
    intro _ _ u
    by_cases hu : s.mem u W
    · obtain ⟨v,uv⟩ := us.2.2.2.1 _ hu
      refine ⟨v,.inl ⟨hu,uv⟩,?_⟩
      intro w hw
      exact (us.2.2.1 _ _ _ _ (hw.resolve_right (fun e => e.1 hu)).2 uv).1.mp rfl
    · exact ⟨u,.inr ⟨hu,rfl⟩,fun _ e => (e.resolve_left (fun a => hu a.1)).2⟩
  obtain ⟨y,hy⟩ := it.2.1 _ nn
  exact ⟨y,f,it,(hy _).mpr rfl⟩

theorem Advance.zero (a : Advance s W σ s.zero x y) : y=x := by
  obtain ⟨_,it,e⟩ := a
  exact (it.2.2.1 _).mp e

theorem advanceZero (h : Models s) (us : UpIso s W E σ) (x : M) :
    Advance s W σ s.zero x x := by
  obtain ⟨y,hy⟩ := advance h us x (numZero s)
  exact hy.zero ▸ hy

theorem Advance.step (a : Advance s W σ n x y) (nn : Num s n) (sm : Succ s n m)
    (hy : s.mem y W) (yz : Graph s σ y z) : Advance s W σ m x z := by
  obtain ⟨f,it,e⟩ := a
  exact ⟨f,it,(it.2.2.2 _ _ _ _ nn sm e).mpr (.inl ⟨hy,yz⟩)⟩

theorem Advance.before (a : Advance s W σ m x z) (nn : Num s n) (sm : Succ s n m) :
    ∃ y, Advance s W σ n x y ∧ (s.mem y W → Graph s σ y z) := by
  obtain ⟨f,it,e⟩ := a
  obtain ⟨y,hy⟩ := it.2.1 _ nn
  have gy := (hy _).mpr rfl
  have st := (it.2.2.2 _ _ _ _ nn sm gy).mp e
  exact ⟨y,⟨f,it,gy⟩,fun hw => (st.resolve_right (fun a => a.1 hw)).2⟩

theorem Advance.mem (a : Advance s W σ n x y) (h : Models s) (us : UpIso s W E σ)
    (nn : Num s n) (hx : s.mem x W) : s.mem y W := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ i, s.mem i Z ↔ s.mem i N ∧
      ∀ v, Advance s W σ i x v → s.mem v W := by separate_fo h
  suffices s.mem n Z from ((hZ _).mp this).2 y a
  apply nn
  refine ⟨(hZ _).mpr ⟨(hN _).mpr (numZero s),?_⟩,?_⟩
  · intro v e
    rw [e.zero]
    exact hx
  intro i hi
  obtain ⟨im,ih⟩ := (hZ _).mp hi
  have ni := (hN _).mp im
  obtain ⟨j,sj⟩ := h.adjoin i i
  refine ⟨j,(hZ _).mpr ⟨(hN _).mpr (succNum h ni sj),?_⟩,sj⟩
  intro v e
  obtain ⟨z,hz,zv⟩ := e.before ni sj
  exact (upEntry h us (zv (ih z hz))).2

theorem Advance.along (a : Advance s W σ n x y) (h : Models s) (us : UpIso s W E σ)
    (nn : Num s n) (hx : s.mem x W) (px : Position s x r k) (pl : Plus s k n l) :
    Position s y r l := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ i, s.mem i Z ↔ s.mem i N ∧
      ∀ v t, Advance s W σ i x v → Plus s k i t → Position s v r t := by separate_fo h
  suffices s.mem n Z from ((hZ _).mp this).2 y l a pl
  apply nn
  refine ⟨(hZ _).mpr ⟨(hN _).mpr (numZero s),?_⟩,?_⟩
  · intro v t e q
    rw [e.zero,q.zero]
    exact px
  intro i hi
  obtain ⟨im,ih⟩ := (hZ _).mp hi
  have ni := (hN _).mp im
  obtain ⟨j,sj⟩ := h.adjoin i i
  refine ⟨j,(hZ _).mpr ⟨(hN _).mpr (succNum h ni sj),?_⟩,sj⟩
  intro v t e q
  obtain ⟨z,hz,zv⟩ := e.before ni sj
  obtain ⟨u,pu,su⟩ := q.prev ni sj
  obtain ⟨w,sw,pw⟩ := us.2.1 _ _ _ _ (zv (hz.mem h us ni hx)) (ih z u hz pu)
  exact succEq h sw su ▸ pw

theorem Advance.diagram (a : Advance s W σ n x y) (h : Models s) (us : UpIso s W E σ)
    (nn : Num s n) (hx : s.mem x W) (hu : s.mem u W) (b : Advance s W σ n u v) :
    (x = u ↔ y = v) ∧ (Edge s E x u ↔ Edge s E y v) := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ i, s.mem i Z ↔ s.mem i N ∧
      ∀ y v, Advance s W σ i x y → Advance s W σ i u v →
        (x = u ↔ y = v) ∧ (Edge s E x u ↔ Edge s E y v) := by separate_fo h
  suffices s.mem n Z from ((hZ _).mp this).2 y v a b
  apply nn
  refine ⟨(hZ _).mpr ⟨(hN _).mpr (numZero s),?_⟩,?_⟩
  · intro y v e q
    rw [e.zero,q.zero]
    exact ⟨Iff.rfl,Iff.rfl⟩
  intro i hi
  obtain ⟨im,ih⟩ := (hZ _).mp hi
  have ni := (hN _).mp im
  obtain ⟨j,sj⟩ := h.adjoin i i
  refine ⟨j,(hZ _).mpr ⟨(hN _).mpr (succNum h ni sj),?_⟩,sj⟩
  intro y v e q
  obtain ⟨z,hz,zy⟩ := e.before ni sj
  obtain ⟨w,hw,wv⟩ := q.before ni sj
  obtain ⟨a,b⟩ := ih z w hz hw
  obtain ⟨c,d⟩ := us.2.2.1 _ _ _ _ (zy (hz.mem h us ni hx)) (wv (hw.mem h us ni hu))
  exact ⟨a.trans c,b.trans d⟩

theorem Advance.thenStep (a : Advance s W σ d x y) (h : Models s) (us : UpIso s W E σ)
    (nd : Num s d) (nn : Num s n) (hy : s.mem y W) (e : Advance s W σ n y z)
    (plus : Plus s d n m) : Advance s W σ m x z := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ i, s.mem i Z ↔ s.mem i N ∧
      ∀ v t, Advance s W σ i y v → Plus s d i t → Advance s W σ t x v := by separate_fo h
  suffices s.mem n Z from ((hZ _).mp this).2 z m e plus
  apply nn
  refine ⟨(hZ _).mpr ⟨(hN _).mpr (numZero s),?_⟩,?_⟩
  · intro v t e q
    rw [e.zero,q.zero]
    exact a
  intro i hi
  obtain ⟨im,ih⟩ := (hZ _).mp hi
  have ni := (hN _).mp im
  obtain ⟨j,sj⟩ := h.adjoin i i
  refine ⟨j,(hZ _).mpr ⟨(hN _).mpr (succNum h ni sj),?_⟩,sj⟩
  intro v t e q
  obtain ⟨w,hw,wv⟩ := e.before ni sj
  obtain ⟨u,pu,su⟩ := q.prev ni sj
  have mw := hw.mem h us ni hy
  exact (ih w u hw pu).step (pu.num h nd ni) su mw (wv mw)

theorem advanceOnto (h : Models s) (b : Built s N L C D J W E) (us : UpIso s W E σ)
    (nn : Num s n) (hy : s.mem y W) (py : Position s y i k) (le : Up s k n) :
    ∃ x, s.mem x W ∧ Advance s W σ n x y := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ i, s.mem i Z ↔ s.mem i N ∧
      ∀ v r t, s.mem v W → Position s v r t → Up s t i →
        ∃ x, s.mem x W ∧ Advance s W σ i x v := by separate_fo h
  suffices s.mem n Z from ((hZ _).mp this).2 y i k hy py le
  apply nn
  refine ⟨(hZ _).mpr ⟨(hN _).mpr (numZero s),?_⟩,?_⟩
  · intro v _ _ hv _ _
    exact ⟨v,hv,advanceZero h us v⟩
  intro i hi
  obtain ⟨im,ih⟩ := (hZ _).mp hi
  have ni := (hN _).mp im
  obtain ⟨j,sj⟩ := h.adjoin i i
  refine ⟨j,(hZ _).mpr ⟨(hN _).mpr (succNum h ni sj),?_⟩,sj⟩
  intro v r t hv pv jt
  have nt := (pv.num h b hv).2
  have ne : t ≠ s.zero := fun e => h.empty i (e ▸ strip (numGood h nt).1 jt (succMem sj))
  obtain ⟨u,uv⟩ := (us.2.2.2.2 _).mpr ⟨hv,r,t,pv,ne⟩
  have hu := (upEntry h us uv).1
  obtain ⟨l,k,_,nk,pu⟩ := b.position hu
  obtain ⟨j',sk,pv'⟩ := us.2.1 _ _ _ _ uv pu
  obtain ⟨rfl,rfl⟩ := pv.unique h pv'
  obtain ⟨x,hx,a⟩ := ih u _ k hu pu ((succOrder h nk sj sk).mp jt)
  exact ⟨x,hx,a.step ni sj hu uv⟩

end ZF.Ray
