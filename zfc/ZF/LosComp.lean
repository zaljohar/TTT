import ZF.LosExt

/-! Comprehension uses the defining column itself as a local witness.
Its selection is made once, before the tested element is varied. -/
namespace ZF.Code.Los
open Stage Product Support Ultra Cyl
variable {M : Type} (s : Str M)

def Defines (b X a E t m w q i k y : M) :=
  ∀ x d, s.mem x X → Update s b X a w i x d →
    (Edge s E k x y ↔ Sat s t m d q)

def Column (b X a V L m v q i k z y : M) :=
  ∃ E t w, World s b X a V L z E t ∧ s.mem w a ∧ View s b z v w ∧
    Defines s b X a E t m w q i k y

namespace Frame
variable {s} {H b I G U X V F Q P B A a C L T z E t m p q v w f d i k y : M}
variable (r : Los.Frame s H b I G U X V F Q P B A a C L T)
include r

theorem column_iff (lab : Annot.lab s L m p q) (hv : s.mem v A) (hz : s.mem z I)
    (wt : World s b X a V L z E t) (hw : s.mem w a) (vw : View s b z v w) :
    Column s b X a V L m v q i k z y ↔ Defines s b X a E t m w q i k y := by
  refine ⟨?_,fun e => ⟨E,t,w,wt,hw,vw,e⟩⟩
  rintro ⟨E',t',w',wt',hw',vw',col⟩ x d hx upd
  obtain rfl := r.factors.1.2 _ _ _ hz wt.1 wt'.1
  obtain rfl := r.view_unique hv hz hw hw' vw vw'
  exact (col _ _ hx upd).trans (typed_unique r.mod r.sy r.au r.lab wt'.2 wt.2 _ _ _ lab _ upd.1)

set_option maxHeartbeats 2000000 in
theorem pick_column (lab : Annot.lab s L m p q) (hi : (store s b).ap m i k)
    (hv : s.mem v A) :
    ∃ g, s.mem g F ∧ ∀ z y, s.mem z I → Graph s g z y →
      Column s b X a V L m v q i k z y := by
  obtain ⟨_,ni,nk⟩ := Shift.app r.sy hi
  obtain ⟨J,hJ,loc⟩ := (r.los _ _ _ lab).1 _ hv
  obtain ⟨K,hK,pt⟩ := r.factors.2.2 _ _ nk (Shift.ns r.sy nk)
  obtain ⟨D,hD,dj,dk⟩ := r.base.2 J K hJ hK
  have h : Models s := r.mod
  have invariant : ∀ z z' y, s.mem z I → s.mem z' I → Graph s D z z' → s.mem y X →
      (Column s b X a V L m v q i k z y ↔ Column s b X a V L m v q i k z' y) := by
    intro z z' y hz hz' e hy
    obtain ⟨E,t,wt⟩ := r.world hz
    obtain ⟨E',t',wt'⟩ := r.world hz'
    obtain ⟨w,hw,vw⟩ := r.view hv hz
    obtain ⟨w',hw',vw'⟩ := r.view hv hz'
    have near := near_base r.af hv vw vw'
    refine (r.column_iff lab hv hz wt hw vw).trans
      (Iff.trans ⟨?_,?_⟩ (r.column_iff lab hv hz' wt' hw' vw').symm)
    · intro col x d' hx pd'
      obtain ⟨d,pd⟩ := r.au.updateVal (r := s.zero) (t := s.zero) (l := s.zero) h r.sy ni hw hx
      exact (pt _ _ _ _ _ _ hz hz' (dk _ e) wt.1 wt'.1 hx hy).symm.trans
        ((col _ _ hx pd).trans (loc _ _ _ _ _ _ _ _ hz hz' (dj _ e) wt wt' pd.1 pd'.1
          (Los.near_update r.au near pd pd')))
    · intro col x d hx pd
      obtain ⟨d',pd'⟩ := r.au.updateVal (r := s.zero) (t := s.zero) (l := s.zero) h r.sy ni hw' hx
      exact (pt _ _ _ _ _ _ hz hz' (dk _ e) wt.1 wt'.1 hx hy).trans
        ((col _ _ hx pd').trans (loc _ _ _ _ _ _ _ _ hz hz' (dj _ e) wt wt' pd.1 pd'.1
          (Los.near_update r.au near pd pd')).symm)
  obtain ⟨g,hg,pick⟩ := r.pickLocal (Column s b X a V L m v q i k)
    (by intro Y; separate_fo h) hD invariant
  refine ⟨g,hg,?_⟩
  intro z y hz gy
  obtain ⟨E,t,wt⟩ := r.world hz
  obtain ⟨w,hw,vw⟩ := r.view hv hz
  obtain ⟨d,hd,col⟩ := (r.theory hz wt).2 _ _ _ _ _ _ hw lab hi
  exact pick z y hz gy ⟨d,hd,E,t,w,wt,hw,vw,col⟩

theorem comp (hd : s.mem d C) (lab : Annot.lab s L m p q) (hi : (store s b).ap m i k) :
    ∃ Y, s.mem Y Q ∧ Defines s b Q C B T m d q i k Y := by
  obtain ⟨_,ni,nk⟩ := Shift.app r.sy hi
  obtain ⟨v,hv,vd⟩ := lift_exists r.mod r.sy r.af r.aq r.atom hd
  obtain ⟨g,hg,col⟩ := r.pick_column lab hi hv
  obtain ⟨Y,hy,gy⟩ := r.project hg
  refine ⟨Y,hy,?_⟩
  intro Z d' hz pd'
  obtain ⟨f,hf,fz⟩ := r.pickRep hz
  obtain ⟨v',pv⟩ := r.af.updateVal (r := s.zero) (t := s.zero) (l := s.zero) r.mod r.sy ni hv hf
  have vd' : Projects s b P v' d' := align_update r.af r.aq vd fz pv pd'
  refine (r.read _ _ _ _ _ _ nk (Shift.ns r.sy nk) fz gy).trans
    ((large_congr r.ultra ?_).trans ((r.los _ _ _ lab).2 _ _ pv.1 pd'.1 vd').symm)
  intro z zi
  obtain ⟨x,fx⟩ := (r.family _ hf).1 _ zi
  obtain ⟨y,gy'⟩ := (r.family _ hg).1 _ zi
  have hx := (MapInto.entry r.mod (r.maps _ hf) fx).2
  obtain ⟨E,t,w,wt,hw,vw,df⟩ := col _ _ zi gy'
  obtain ⟨w',pw⟩ := r.au.updateVal (r := s.zero) (t := s.zero) (l := s.zero) r.mod r.sy ni hw hx
  have vw' : View s b z v' w' := align_update r.af r.au vw fx pv pw
  exact (r.rel_iff zi wt.1 hf hg fx gy').trans
    ((df _ _ hx pw).trans (r.event lab pv.1 zi wt pw.1 vw').symm)

theorem typed : TypedConditions s b Q C B L T :=
  ⟨fun _ _ hy hd => r.ext hy hd, fun _ _ _ _ _ _ hd lab hi => r.comp hd lab hi⟩

end Frame
end ZF.Code.Los
