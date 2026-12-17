import ZF.LosBase

/-! Boolean and atomic induction steps for uniform support and Łoś transfer. -/
namespace ZF.Code.Los.Frame
open Stage Product Support Ultra Cyl
variable {M : Type} {s : Str M}
  {H b I G U X V F Q P B A a C L T z E t m p q v w f g i j k l : M}
variable (r : Los.Frame s H b I G U X V F Q P B A a C L T)
include r

theorem rel_iff {x y : M} (hz : s.mem z I) (he : Graph s V z E)
    (hf : s.mem f F) (hg : s.mem g F) (fx : Graph s f z x) (gy : Graph s g z y) :
    Rel s V k l f g z ↔ Iter.edge s E k l x y := by
  refine ⟨?_,fun e => ⟨E,x,y,he,fx,gy,e⟩⟩
  rintro ⟨D,u,d,hd,fu,gd,e⟩
  obtain rfl := r.factors.1.2 _ _ _ hz he hd
  obtain rfl := (r.family _ hf).2 _ _ _ hz fx fu
  obtain rfl := (r.family _ hg).2 _ _ _ hz gy gd
  exact e

theorem bot_step (hm : (store s b).env m) :
    Uniform s b I G X V A a L m (o s) ∧ Transfer s b U X V P A a C L T m (o s) := by
  constructor
  · intro v _
    obtain ⟨J,hJ⟩ := r.base.1
    exact ⟨J,hJ,fun _ _ _ _ _ _ _ _ _ _ _ wt wt' hw hw' _ =>
      iff_of_false ((wt.2.1 _ hm).2 _ hw) ((wt'.2.1 _ hm).2 _ hw')⟩
  · intro v d _ hd _
    refine iff_of_false ((r.ev.1 _ hm).2 _ hd) ?_
    rintro ⟨D,hD,ed⟩
    obtain ⟨z,hz⟩ := r.ultra.1.2.2.1 _ hD
    obtain ⟨_,_,_,wt,hw,_,e⟩ := ed z hz
    exact ((wt.2.1 _ hm).2 _ hw) e

theorem uniform_atom (ni : (store s b).num i) (nj : (store s b).num j)
    (R : M → M → M → Prop)
    (eval : ∀ z E t w x y, World s b X a V L z E t → s.mem w a →
      Get s w i x → Get s w j y → (Sat s t m w q ↔ R E x y))
    (loc : ∃ J, s.mem J G ∧ ∀ i j E D x y, s.mem i I → s.mem j I → Graph s J i j →
      Graph s V i E → Graph s V j D → s.mem x X → s.mem y X → (R E x y ↔ R D x y)) :
    Uniform s b I G X V A a L m q := by
  intro v hv
  obtain ⟨J,hJ,pi⟩ := r.point ni hv
  obtain ⟨K,hK,pj⟩ := r.point nj hv
  obtain ⟨D,hD,dj,dk⟩ := r.base.2 J K hJ hK
  obtain ⟨Y,hY,pt⟩ := loc
  obtain ⟨W,hW,wd,wy⟩ := r.base.2 D Y hD hY
  refine ⟨W,hW,?_⟩
  intro z z' E E' t t' w w' hz hz' e wt wt' hw hw' near
  have val := (r.au _).mp hw
  have val' := (r.au _).mp hw'
  obtain ⟨x,hx⟩ := val.2.1 _ ni
  obtain ⟨y,hy⟩ := val.2.1 _ nj
  obtain ⟨x',hx'⟩ := val'.2.1 _ ni
  obtain ⟨y',hy'⟩ := val'.2.1 _ nj
  obtain rfl := pi _ _ _ _ _ _ hz hz' (dj _ (wd _ e)) near hx hx'
  obtain rfl := pj _ _ _ _ _ _ hz hz' (dk _ (wd _ e)) near hy hy'
  exact (eval _ _ _ _ _ _ wt hw hx hy).trans
    ((pt _ _ _ _ _ _ hz hz' (wy _ e) wt.1 wt'.1 (val.typed r.mod hx).2
      (val.typed r.mod hy).2).trans (eval _ _ _ _ _ _ wt' hw' hx' hy').symm)

theorem eq_step (hi : (store s b).ap m i k) (hj : (store s b).ap m j k) :
    Uniform s b I G X V A a L m (eqF s i j) ∧
    Transfer s b U X V P A a C L T m (eqF s i j) := by
  have ni := (Shift.app r.sy hi).2.1
  have nj := (Shift.app r.sy hj).2.1
  constructor
  · apply r.uniform_atom ni nj (fun _ => Eq)
    · exact fun _ _ _ _ _ _ wt => (wt.2.2.1 _ _ _ _ hi hj).2 _ _ _
    · obtain ⟨J,hJ⟩ := r.base.1
      exact ⟨J,hJ,fun _ _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩
  · intro v d hv hd vd
    obtain ⟨lab,ev⟩ := r.ev.2.1 _ _ _ _ hi hj
    have val := (r.af _).mp hv
    obtain ⟨f,hf⟩ := val.2.1 _ ni
    obtain ⟨g,hg⟩ := val.2.1 _ nj
    obtain ⟨a',ha'⟩ := ((r.aq _).mp hd).2.1 _ ni
    obtain ⟨b',hb'⟩ := ((r.aq _).mp hd).2.1 _ nj
    refine (ev _ _ _ hd ha' hb').trans ((match_eq r.mod r.ultra.1 r.family
      r.atom.1 r.atom.2.1 (vd _ _ _ ni hf ha') (vd _ _ _ nj hg hb')).trans
      (large_congr r.ultra ?_))
    intro z hz
    obtain ⟨w,hw,vw⟩ := r.view hv hz
    obtain ⟨x,hx⟩ := ((r.au _).mp hw).2.1 _ ni
    obtain ⟨y,hy⟩ := ((r.au _).mp hw).2.1 _ nj
    obtain ⟨E,t,wt⟩ := r.world hz
    refine Iff.trans ?_ (((wt.2.2.1 _ _ _ _ hi hj).2 _ _ _ hw hx hy).symm.trans
      (r.event lab hv hz wt hw vw).symm)
    have fx := vw _ _ _ ni hf hx
    have gy := vw _ _ _ nj hg hy
    constructor
    · rintro ⟨d',fd,gd⟩
      exact ((r.family _ (val.typed r.mod hf).2).2 _ _ _ hz fx fd).trans
        ((r.family _ (val.typed r.mod hg).2).2 _ _ _ hz gd gy)
    · rintro rfl
      exact ⟨x,fx,gy⟩

theorem mem_step (hi : (store s b).ap m i k) (hj : (store s b).ap m j (su s k)) :
    Uniform s b I G X V A a L m (memF s i j) ∧
    Transfer s b U X V P A a C L T m (memF s i j) := by
  obtain ⟨_,ni,nk⟩ := Shift.app r.sy hi
  obtain ⟨_,nj,nl⟩ := Shift.app r.sy hj
  constructor
  · exact r.uniform_atom ni nj (fun E => Iter.edge s E k (su s k))
      (fun _ _ _ _ _ _ wt => (wt.2.2.2.1 _ _ _ _ hi hj).2 _ _ _)
      (r.factors.2.2 _ _ nk nl)
  · intro v d hv hd vd
    obtain ⟨lab,ev⟩ := r.ev.2.2.1 _ _ _ _ hi hj
    have val := (r.af _).mp hv
    obtain ⟨f,hf⟩ := val.2.1 _ ni
    obtain ⟨g,hg⟩ := val.2.1 _ nj
    obtain ⟨a',ha'⟩ := ((r.aq _).mp hd).2.1 _ ni
    obtain ⟨b',hb'⟩ := ((r.aq _).mp hd).2.1 _ nj
    refine (ev _ _ _ hd ha' hb').trans ((r.read _ _ _ _ _ _ nk nl
      (vd _ _ _ ni hf ha') (vd _ _ _ nj hg hb')).trans (large_congr r.ultra ?_))
    intro z hz
    obtain ⟨w,hw,vw⟩ := r.view hv hz
    obtain ⟨x,hx⟩ := ((r.au _).mp hw).2.1 _ ni
    obtain ⟨y,hy⟩ := ((r.au _).mp hw).2.1 _ nj
    obtain ⟨E,t,wt⟩ := r.world hz
    exact (r.rel_iff hz wt.1 (val.typed r.mod hf).2 (val.typed r.mod hg).2
      (vw _ _ _ ni hf hx) (vw _ _ _ nj hg hy)).trans
      (((wt.2.2.2.1 _ _ _ _ hi hj).2 _ _ _ hw hx hy).symm.trans
        (r.event lab hv hz wt hw vw).symm)

set_option maxHeartbeats 2000000 in
theorem imp_step {q' p' : M} (lp : Annot.lab s L m p p') (lq : Annot.lab s L m q q')
    (up : Uniform s b I G X V A a L m p') (uq : Uniform s b I G X V A a L m q')
    (tp : Transfer s b U X V P A a C L T m p') (tq : Transfer s b U X V P A a C L T m q') :
    Uniform s b I G X V A a L m (impF s p' q') ∧
    Transfer s b U X V P A a C L T m (impF s p' q') := by
  constructor
  · intro v hv
    obtain ⟨J,hJ,j⟩ := up v hv
    obtain ⟨K,hK,k⟩ := uq v hv
    obtain ⟨D,hD,dj,dk⟩ := r.base.2 J K hJ hK
    refine ⟨D,hD,?_⟩
    intro z z' E E' t t' w w' hz hz' e wt wt' hw hw' near
    exact ((wt.2.2.2.2.1 _ _ _ _ _ lp lq).2 _ hw).trans
      ((imp_congr (j _ _ _ _ _ _ _ _ hz hz' (dj _ e) wt wt' hw hw' near)
        (k _ _ _ _ _ _ _ _ hz hz' (dk _ e) wt wt' hw hw' near)).trans
          ((wt'.2.2.2.2.1 _ _ _ _ _ lp lq).2 _ hw').symm)
  · intro v d hv hd vd
    obtain ⟨lab,ev⟩ := r.ev.2.2.2.1 _ _ _ _ _ lp lq
    have h : Models s := r.mod
    refine (ev _ hd).trans ((imp_congr (tp _ _ hv hd vd) (tq _ _ hv hd vd)).trans
      ((large_imp r.ultra ?_).symm.trans (large_congr r.ultra ?_)))
    · separate_fo h
    · intro z hz
      obtain ⟨w,hw,vw⟩ := r.view hv hz
      obtain ⟨E,t,wt⟩ := r.world hz
      exact (imp_congr (r.event lp hv hz wt hw vw) (r.event lq hv hz wt hw vw)).trans
        (((wt.2.2.2.2.1 _ _ _ _ _ lp lq).2 _ hw).symm.trans (r.event lab hv hz wt hw vw).symm)
end ZF.Code.Los.Frame
