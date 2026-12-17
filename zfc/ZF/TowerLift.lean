import ZF.OrbitMatch

/-!
# Equivariant bijections of supported powers

Each map in the lift is an internal set of ordered pairs. The support
family S is shared by both actions. Equivariance transports each support
itself, without increasing it. We use the membership characterization of
direct image and also prove its equivalence to the existential description.
-/
namespace ZF.Orbit
open Tower Stage
variable {M : Type} (s : Str M)

def PreservesMem (X Y p U V : M) :=
  ∀ x y, s.mem x X → s.mem y Y → Graph s p x y → (s.mem x U ↔ s.mem y V)

def Images (X Y P Q p q : M) :=
  ∀ z, s.mem z q ↔ ∃ U V, z = s.pair U V ∧ s.mem U P ∧ s.mem V Q ∧ PreservesMem s X Y p U V

def Lifted (G X Y P C Q D p q : M) :=
  Isomorphism s G P C Q D q ∧ Images s X Y P Q p q ∧
  ∀ U V, Graph s q U V →
    PreservesMem s X Y p U V ∧ ∀ y, s.mem y V ↔ ∃ x, s.mem x U ∧ Graph s p x y

def LiftSpec :=
  ∀ G S X A Y B P C Q D p,
  Next s G S X A P C → Next s G S Y B Q D → Isomorphism s G X A Y B p →
  ∃ q, Lifted s G X Y P C Q D p q

variable {s} {G S X A Y B P C Q D p q U V W Z g : M}

lemma carries_iff (iso : Isomorphism s G X A Y B p) (hg : s.mem g G)
    (a : PreservesMem s X Y p U V) (b : PreservesMem s X Y p W Z) :
    Carries s X A g U W ↔ Carries s Y B g V Z := by
  constructor
  · intro ac y z hy hz gyz
    obtain ⟨x,hx,xy⟩ := iso.2.1.2.1 _ hy
    obtain ⟨w,hw,wz⟩ := iso.2.1.2.1 _ hz
    have gxw := (iso.2.2 _ _ _ _ _ hg hx hw hy hz xy wz).mpr gyz
    exact (a _ _ hx hy xy).symm.trans ((ac _ _ hx hw gxw).trans (b _ _ hw hz wz))
  · intro ac x w hx hw gxw
    obtain ⟨y,hy,xy⟩ := iso.2.1.1 _ hx
    obtain ⟨z,hz,wz⟩ := iso.2.1.1 _ hw
    have gyz := (iso.2.2 _ _ _ _ _ hg hx hw hy hz xy wz).mp gxw
    exact (a _ _ hx hy xy).trans ((ac _ _ hy hz gyz).trans (b _ _ hw hz wz).symm)

lemma imagesExist (h : Models s) (X Y P Q p : M) : ∃! q, Images s X Y P Q p q := by
  obtain ⟨K,hK⟩ := TreeRec.pairBox h P Q
  obtain ⟨f,hf⟩ : ∃ f, ∀ z, s.mem z f ↔ s.mem z K ∧
      ∃ U V, z = s.pair U V ∧ s.mem U P ∧ s.mem V Q ∧ PreservesMem s X Y p U V := by
    separate_fo h
  have im : Images s X Y P Q p f := by
    intro z
    refine (hf z).trans ⟨And.right,fun a => ⟨?_,a⟩⟩
    obtain ⟨U,V,rfl,hu,hv,_⟩ := a
    exact hK _ _ hu hv
  exact ⟨f,im,fun _ hi => h.ext (fun z => (hi z).trans (im z).symm)⟩

lemma imageGraph (h : Models s) (im : Images s X Y P Q p q) :
    Graph s q U V ↔ s.mem U P ∧ s.mem V Q ∧ PreservesMem s X Y p U V := by
  refine (im _).trans ⟨?_,fun a => ⟨U,V,rfl,a⟩⟩
  rintro ⟨u,v,e,a⟩
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  exact a

lemma imagesBij (h : Models s) (nx : Next s G S X A P C) (ny : Next s G S Y B Q D)
    (iso : Isomorphism s G X A Y B p) (im : Images s X Y P Q p q) : Bij s P Q q := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨su,F,hf,fix⟩ := (nx.1 _).mp hu
    obtain ⟨v,hv⟩ : ∃ v, ∀ y, s.mem y v ↔ s.mem y Y ∧ ∃ x, s.mem x u ∧ Graph s p x y := by
      separate_fo h
    have pv : PreservesMem s X Y p u v := by
      intro x y hx hy xy
      refine Iff.trans ?_ (hv _).symm
      refine ⟨fun xu => ⟨hy,x,xu,xy⟩,?_⟩
      rintro ⟨_,z,zu,zy⟩
      exact (iso.2.1.2.2.2 _ _ _ (su _ zu) hx hy zy xy) ▸ zu
    have vQ : s.mem v Q := (ny.1 _).mpr ⟨fun _ e => ((hv _).mp e).1,F,hf,
      fun g hg hF => (carries_iff iso hg pv pv).mp (fix _ hg hF)⟩
    exact ⟨v,vQ,(imageGraph h im).mpr ⟨hu,vQ,pv⟩⟩
  · intro v hv
    obtain ⟨sv,F,hf,fix⟩ := (ny.1 _).mp hv
    obtain ⟨u,hu⟩ : ∃ u, ∀ x, s.mem x u ↔ s.mem x X ∧ ∃ y, s.mem y v ∧ Graph s p x y := by
      separate_fo h
    have pu : PreservesMem s X Y p u v := by
      intro x y hx hy xy
      refine (hu _).trans ⟨?_,fun yv => ⟨hx,y,yv,xy⟩⟩
      rintro ⟨_,z,zv,xz⟩
      exact (iso.2.1.2.2.1 _ _ _ hx (sv _ zv) hy xz xy) ▸ zv
    have uP : s.mem u P := (nx.1 _).mpr ⟨fun _ e => ((hu _).mp e).1,F,hf,
      fun g hg hF => (carries_iff iso hg pu pu).mpr (fix _ hg hF)⟩
    exact ⟨u,uP,(imageGraph h im).mpr ⟨uP,hv,pu⟩⟩
  · intro u v w _ hv hw uv uw
    apply h.ext
    intro y
    by_cases hy : s.mem y Y
    · obtain ⟨x,hx,xy⟩ := iso.2.1.2.1 _ hy
      exact (((imageGraph h im).mp uv).2.2 _ _ hx hy xy).symm.trans
        (((imageGraph h im).mp uw).2.2 _ _ hx hy xy)
    · exact ⟨fun e => (hy (((ny.1 _).mp hv).1 _ e)).elim,
        fun e => (hy (((ny.1 _).mp hw).1 _ e)).elim⟩
  · intro u w v hu hw _ uv wv
    apply h.ext
    intro x
    by_cases hx : s.mem x X
    · obtain ⟨y,hy,xy⟩ := iso.2.1.1 _ hx
      exact (((imageGraph h im).mp uv).2.2 _ _ hx hy xy).trans
        (((imageGraph h im).mp wv).2.2 _ _ hx hy xy).symm
    · exact ⟨fun e => (hx (((nx.1 _).mp hu).1 _ e)).elim,
        fun e => (hx (((nx.1 _).mp hw).1 _ e)).elim⟩

theorem lifted (h : Models s) (nx : Next s G S X A P C) (ny : Next s G S Y B Q D)
    (iso : Isomorphism s G X A Y B p) (im : Images s X Y P Q p q) :
    Lifted s G X Y P C Q D p q := by
  refine ⟨⟨?_,imagesBij h nx ny iso im,?_⟩,im,?_⟩
  · intro z hz
    obtain ⟨u,v,e,hu,hv,_⟩ := (im _).mp hz
    exact ⟨u,v,e,hu,hv⟩
  · intro g u w v z hg hu hw hv hz uv wz
    rw [transfer h nx.2 hg hu hw,transfer h ny.2 hg hv hz]
    exact carries_iff iso hg ((imageGraph h im).mp uv).2.2 ((imageGraph h im).mp wz).2.2
  · intro u v uv
    obtain ⟨hu,hv,pm⟩ := (imageGraph h im).mp uv
    refine ⟨pm,?_⟩
    intro y
    constructor
    · intro yv
      have hy := ((ny.1 _).mp hv).1 _ yv
      obtain ⟨x,hx,xy⟩ := iso.2.1.2.1 _ hy
      exact ⟨x,(pm _ _ hx hy xy).mpr yv,xy⟩
    · rintro ⟨x,xu,xy⟩
      obtain ⟨a,b,e,_,hb⟩ := iso.1 _ xy
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
      exact (pm _ _ (((nx.1 _).mp hu).1 _ xu) hb xy).mp xu

theorem lift (h : Models s) : LiftSpec s := by
  intro G S X A Y B P C Q D p nx ny iso
  obtain ⟨q,im⟩ := (imagesExist h X Y P Q p).exists
  exact ⟨q,lifted h nx ny iso im⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
def liftSentence : Sentence LiftSpec := by reify_fo
theorem liftClosed : (purify liftSentence.form).Closed := by
  apply purify_closed
  check_fo_closed

theorem pure_lift : Proves PureZFC (purify liftSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro U _ r h v
  exact (liftSentence.correct r v).mpr (lift h)

end ZF.Orbit
