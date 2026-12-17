import ZF.RadiusPlus

namespace ZF.Ray
open Stage
variable {M : Type} {s : Str M} {r N L C D J W E X H U n x i k l m P : M}

theorem Position.num (px : Position s x i k) (h : Models s) (b : Built s N L C D J W E)
    (hx : s.mem x W) : Num s i ∧ Num s k := by
  obtain ⟨j,u,nj,nu,py⟩ := b.position hx
  obtain ⟨rfl,rfl⟩ := px.unique h py
  exact ⟨nj,nu⟩

theorem ballLevel (h : Models s) (b : Built s N L C D J W E) (pr : Tower.Profile s N P)
    (reg : Tower.Region s W P X) (a : Balls s W X H) (nn : Num s n) (hu : Graph s H n U)
    (hx : s.mem x W) (px : Position s x r k) (pi : Graph s P r m) (kl : Plus s k n l) :
    s.mem x U ↔ Up s l m := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ i, s.mem i Z ↔ s.mem i N ∧
      ∀ V y u v, Graph s H i V → s.mem y W → Position s y r u →
        Plus s u i v → (s.mem y V ↔ Up s v m) := by separate_fo h
  suffices s.mem n Z from ((hZ _).mp this).2 U x k l hu hx px kl
  apply nn
  refine ⟨(hZ _).mpr ⟨(hN _).mpr (numZero s),?_⟩,?_⟩
  · intro V y u v hv hy py uv
    obtain rfl := (a.2.2.1 _).mp hv
    have ev := uv.zero
    subst v
    refine (reg _).trans ⟨?_,fun e => ⟨hy,r,u,m,py,pi,e⟩⟩
    rintro ⟨_,r',u',m',py',pm,e⟩
    obtain ⟨rfl,rfl⟩ := py.unique h py'
    obtain rfl := pr.2.2 _ _ _ pi pm
    exact e
  intro i hi
  obtain ⟨im,ih⟩ := (hZ _).mp hi
  have ni := (hN _).mp im
  obtain ⟨j,sj⟩ := h.adjoin i i
  refine ⟨j,(hZ _).mpr ⟨(hN _).mpr (succNum h ni sj),?_⟩,sj⟩
  intro V y u v hv hy py uv
  obtain ⟨T,hT⟩ := a.2.1 _ ni
  have gt := (hT _).mpr rfl
  have wd := (a.2.2.2 _ _ _ _ ni sj gt).mp hv
  obtain ⟨e,ue,ev⟩ := uv.prev ni sj
  constructor
  · intro yv
    obtain ⟨_,r',u',k',z,py',sk,pz,hz⟩ := (wd _).mp yv
    obtain ⟨rfl,rfl⟩ := py.unique h py'
    exact (ih _ _ _ _ gt ((a.tail h b (regionTail h reg) ni gt).1 _ hz)
      pz (ue.leftSucc h ni sk ev)).mp hz
  · intro le
    obtain ⟨nr,nu⟩ := py.num h b hy
    obtain ⟨k',sk⟩ := h.adjoin u u
    obtain ⟨z,hz,pz⟩ := b.existsAt h nr (succNum h nu sk)
    exact (wd _).mpr ⟨hy,r,u,k',z,py,sk,pz,(ih _ _ _ _ gt hz pz (ue.leftSucc h ni sk ev)).mpr le⟩

end ZF.Ray
