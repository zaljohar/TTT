import ZF.RestoreView
import ZF.RadiusShared

/-!
# Equivariance at the shared endpoint

For each g and each pair of source points, the same element j must
transport both of their images. It may depend on both points. This is
the precise conclusion of the finite-extension argument Ray.shared.
-/
namespace ZF.Restore
open Stage Tower Orbit
variable {M : Type} {s : Str M}
  {W U X Y Z A B C D p q r j G S V e : M}

lemma cleanAlign (h : Models s) (hp : Bij s W X p) (hj : Bij s U X j) :
    ∃ r, CleanBij s W U r ∧ Align s W U X p j r := by
  obtain ⟨g,bg,ag⟩ := align h hp hj
  obtain ⟨r,hr⟩ : ∃ r, ∀ t, s.mem t r ↔ s.mem t g ∧
    ∃ x u, t = s.pair x u ∧ s.mem x W ∧ s.mem u U := by separate_fo h
  have back (x u) (e : Graph s r x u) : Graph s g x u := ((hr _).mp e).1
  refine ⟨r,⟨⟨?_,?_,?_,?_⟩,fun _ e => ((hr _).mp e).2⟩,?_⟩
  · intro x hx
    obtain ⟨u,hu,xu⟩ := bg.1 _ hx
    exact ⟨u,hu,(hr _).mpr ⟨xu,x,u,rfl,hx,hu⟩⟩
  · intro u hu
    obtain ⟨x,hx,xu⟩ := bg.2.1 _ hu
    exact ⟨x,hx,(hr _).mpr ⟨xu,x,u,rfl,hx,hu⟩⟩
  · exact fun _ _ _ hx hy hz xy xz => bg.2.2.1 _ _ _ hx hy hz (back _ _ xy) (back _ _ xz)
  · exact fun _ _ _ hx hy hz xz yz => bg.2.2.2 _ _ _ hx hy hz (back _ _ xz) (back _ _ yz)
  · exact fun _ _ _ hx hu hz xu => ag _ _ _ hx hu hz (back _ _ xu)

/-- Q γ = α P, with all graphs read in the indicated carriers. -/
def Commutes (s : Str M) (X Y p U V q e r : M) :=
  ∀ x y u v, s.mem x X → s.mem y Y → s.mem u U → s.mem v V →
    Graph s r x u → Graph s p x y → Graph s q u v → Graph s e y v

theorem conjugate (h : Models s) (ac : Action s G S X A) (au : Action s G S U C)
    (av : Action s G S V D) (bp : Bij s X Y p) (bq : Bij s U V q)
    (ie : Isomorphism s G Y B V D e) (sh : Ray.Shared s G X A Y B p U C V D q) :
    ∃ r, Isomorphism s G X A U C r ∧ Commutes s X Y p U V q e r := by
  obtain ⟨k,bk,mul⟩ := comp h bp ie.2.1
  obtain ⟨r,⟨br,cl⟩,al⟩ := cleanAlign h bk.1 bq
  have cm : Commutes s X Y p U V q e r := by
    intro x y u v hx hy hu hv xu xy uv
    obtain ⟨w,hw,yw⟩ := ie.2.1.1 _ hy
    obtain rfl := bk.1.2.2.1 _ _ _ hx hv hw (al _ _ _ hx hu hv xu uv)
      (mul _ _ _ hx hy hw xy yw)
    exact yw
  refine ⟨r,⟨cl,br,?_⟩,cm⟩
  intro g x z u w hg hx hz hu hw xu zw
  obtain ⟨j,hj,jp,jq⟩ := sh _ _ _ hg hx hu
  obtain ⟨y,hy,xy⟩ := bp.1 _ hx
  obtain ⟨v,hv,uv⟩ := bq.1 _ hu
  have yv := cm _ _ _ _ hx hy hu hv xu xy uv
  have forward (z w) (hz : s.mem z X) (hw : s.mem w U)
      (xz : act s A g x z) (uw : act s C g u w) : Graph s r z w := by
    obtain ⟨a,ha,za⟩ := bp.1 _ hz
    obtain ⟨d,hd,wd⟩ := bq.1 _ hw
    obtain ⟨b,hb,ab⟩ := ie.2.1.1 _ ha
    have ya := jp _ _ _ hz hy ha xz xy za
    have vd := jq _ _ _ hw hv hd uw uv wd
    have vb := (ie.2.2 _ _ _ _ _ hj hy ha hv hb yv ab).mp ya
    obtain rfl := (av.1 _ hj).2.2.1 _ _ _ hv hd hb vd vb
    obtain ⟨w',hw',zw'⟩ := br.1 _ hz
    obtain ⟨d',hd',wd'⟩ := bq.1 _ hw'
    have ad' := cm _ _ _ _ hz ha hw' hd' zw' za wd'
    obtain rfl := ie.2.1.2.2.1 _ _ _ ha hd hd' ab ad'
    obtain rfl := bq.2.2.2 _ _ _ hw hw' hd wd wd'
    exact zw'
  constructor
  · intro xz
    obtain ⟨w',hw',uw'⟩ := (au.1 _ hg).1 _ hu
    obtain rfl := br.2.2.1 _ _ _ hz hw hw' zw (forward _ _ hz hw' xz uw')
    exact uw'
  · intro uw
    obtain ⟨z',hz',xz'⟩ := (ac.1 _ hg).1 _ hx
    obtain rfl := br.2.2.2 _ _ _ hz hz' hw zw (forward _ _ hz' hw xz' uw)
    exact xz'

end ZF.Restore
