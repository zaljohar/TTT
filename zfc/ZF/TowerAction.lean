import ZF.TowerBase

/-! Lifting the actions. All images, including the image under an inverse,
are defined by formulas in the object language of the model. -/
namespace ZF.Tower
variable {M : Type} {s : Str M} {G S X A Y B g k j r U V W Z : M}

theorem image (h : Models s) (a : Action s G S X A) (b : Next s G S X A Y B)
    (hg : s.mem g G) (hu : s.mem U Y) :
    ∃ V, s.mem V Y ∧ act s B g U V := by
  obtain ⟨su,D,hd,hs⟩ := (b.1 U).mp hu
  obtain ⟨V,hv⟩ : ∃ V, ∀ y, s.mem y V ↔ s.mem y X ∧ ∃ x, s.mem x U ∧ act s A g x y := by
    separate_fo h
  have sv : Sub s V X := fun y hy => ((hv y).mp hy).1
  have pg := a.1 _ hg
  have cv := (direct pg su sv).mpr hv
  obtain ⟨F,hf,conj⟩ := a.2.2 g D hg hd
  have mem : s.mem V Y := by
    refine (b.1 _).mpr ⟨sv,F,hf,?_⟩
    intro j hj hF y z hy hz jyz
    obtain ⟨k,hk,hD,ck⟩ := conj j hj hF
    obtain ⟨x,hx,gxy⟩ := pg.2.1 y hy
    obtain ⟨w,hw,kxw⟩ := (a.1 _ hk).1 x hx
    have gwz := ck _ _ _ _ hx hy hz hw gxy jyz kxw
    exact (cv _ _ hx hy gxy).symm.trans
      ((hs _ hk hD _ _ hx hw kxw).trans (cv _ _ hw hz gwz))
  exact ⟨V,mem,(transfer h b.2 hg hu mem).mpr cv⟩

theorem liftInverse (h : Models s) (b : Next s G S X A Y B)
    (hg : s.mem g G) (hj : s.mem j G) (inv : Inverse s X A g j) :
    Inverse s Y B g j := by
  intro U V hu hv
  rw [transfer h b.2 hg hu hv,transfer h b.2 hj hv hu]
  exact ⟨fun cg y x hy hx jx => (cg _ _ hx hy ((inv _ _ hx hy).mpr jx)).symm,
    fun cj x y hx hy gy => (cj _ _ hy hx ((inv _ _ hx hy).mp gy)).symm⟩

theorem imageUnique (h : Models s) (a : Action s G S X A) (b : Next s G S X A Y B)
    (hg : s.mem g G) (hu : s.mem U Y) (hv : s.mem V Y) (hw : s.mem W Y)
    (uv : act s B g U V) (uw : act s B g U W) : V = W := by
  have sy {P : M} (hp : s.mem P Y) := ((b.1 _).mp hp).1
  have cv := (direct (a.1 g hg) (sy hu) (sy hv)).mp ((transfer h b.2 hg hu hv).mp uv)
  have cw := (direct (a.1 g hg) (sy hu) (sy hw)).mp ((transfer h b.2 hg hu hw).mp uw)
  exact h.ext (fun x => (cv _).trans (cw _).symm)

theorem liftPerm (h : Models s) (a : Action s G S X A) (b : Next s G S X A Y B)
    (hg : s.mem g G) : Perm s Y B g := by
  obtain ⟨j,hj,inv⟩ := a.2.1 g hg
  have back := liftInverse h b hg hj inv
  refine ⟨fun _ hu => image h a b hg hu,?_,?_,?_⟩
  · intro V hv
    obtain ⟨U,hu,jvu⟩ := image h a b hj hv
    exact ⟨U,hu,(back _ _ hu hv).mpr jvu⟩
  · exact fun _ _ _ hu hv hw => imageUnique h a b hg hu hv hw
  · intro U V W hu hv hw guw gvw
    exact imageUnique h a b hj hw hu hv ((back _ _ hu hw).mp guw) ((back _ _ hv hw).mp gvw)

theorem liftConj (h : Models s) (a : Action s G S X A) (b : Next s G S X A Y B)
    (hg : s.mem g G) (hj : s.mem j G) (hk : s.mem k G)
    (ck : Conj s X A g j k) : Conj s Y B g j k := by
  intro U V Z W hu hv hz hw guv jvz kuw
  have cg := (transfer h b.2 hg hu hv).mp guv
  have cj := (transfer h b.2 hj hv hz).mp jvz
  have ci := (transfer h b.2 hk hu hw).mp kuw
  apply (transfer h b.2 hg hw hz).mpr
  intro w z hW hZ gwz
  obtain ⟨x,hx,kxw⟩ := (a.1 _ hk).2.1 _ hW
  obtain ⟨y,hy,gxy⟩ := (a.1 _ hg).1 _ hx
  obtain ⟨z',hz',jyz'⟩ := (a.1 _ hj).1 _ hy
  have he := (a.1 _ hg).2.2.1 _ _ _ hW hZ hz' gwz
    (ck _ _ _ _ hx hy hz' hW gxy jyz' kxw)
  subst z'
  exact (ci _ _ hx hW kxw).symm.trans ((cg _ _ hx hy gxy).trans (cj _ _ hy hZ jyz'))

theorem liftAction (h : Models s) (a : Action s G S X A) (b : Next s G S X A Y B) :
    Action s G S Y B := by
  refine ⟨fun _ hg => liftPerm h a b hg,?_,?_⟩
  · intro g hg
    obtain ⟨j,hj,inv⟩ := a.2.1 _ hg
    exact ⟨j,hj,liftInverse h b hg hj inv⟩
  · intro g D hg hd
    obtain ⟨F,hf,fc⟩ := a.2.2 _ _ hg hd
    refine ⟨F,hf,?_⟩
    intro j hj hF
    obtain ⟨k,hk,hD,conj⟩ := fc j hj hF
    exact ⟨k,hk,hD,liftConj h a b hg hj hk conj⟩

theorem liftFixed (h : Models s) (b : Next s G S X A Y B) : Fixed s G S Y B := by
  intro U hu
  obtain ⟨_,D,hd,hs⟩ := (b.1 U).mp hu
  exact ⟨D,hd,fun g hg hD => (transfer h b.2 hg hu hu).mpr (hs g hg hD)⟩

/-- Every multiplication equation true at the base propagates upward.
This does not require that indices act faithfully. -/
def Product (s : Str M) (X A g j k : M) : Prop :=
  ∀ x y z, s.mem x X → s.mem y X → s.mem z X →
    act s A g x y → act s A j y z → act s A k x z

theorem liftProduct (h : Models s) (a : Action s G S X A) (b : Next s G S X A Y B)
    (hg : s.mem g G) (hj : s.mem j G) (hk : s.mem k G)
    (p : Product s X A g j k) : Product s Y B g j k := by
  intro U V W hu hv hw guv jvw
  have cg := (transfer h b.2 hg hu hv).mp guv
  have cj := (transfer h b.2 hj hv hw).mp jvw
  apply (transfer h b.2 hk hu hw).mpr
  intro x z hx hz kxz
  obtain ⟨y,hy,gxy⟩ := (a.1 _ hg).1 _ hx
  obtain ⟨z',hz',jyz'⟩ := (a.1 _ hj).1 _ hy
  have he := (a.1 _ hk).2.2.1 _ _ _ hx hz hz' kxz (p _ _ _ hx hy hz' gxy jyz')
  subst z'
  exact (cg _ _ hx hy gxy).trans (cj _ _ hy hz jyz')

end ZF.Tower
