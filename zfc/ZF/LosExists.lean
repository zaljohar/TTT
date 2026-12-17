import ZF.LosAtomic

/-!
The support of the existential body at a single dummy extension controls
all possible witnesses. This permits an internal choice argument for a
locally constant function, before applying the induction hypothesis.
-/
namespace ZF.Code.Los
open Stage Product Support Ultra Cyl
variable {M : Type} (s : Str M)

def Can (b X a V L m v q z x : M) :=
  ∃ E t w d, World s b X a V L z E t ∧ s.mem w a ∧ View s b z v w ∧
    Cons s b X a w x d ∧ Sat s t m d q

namespace Frame
variable {s} {H b I G U X V F Q P B A a C L T z E t m p q v w f d k x : M}
variable (r : Los.Frame s H b I G U X V F Q P B A a C L T)
include r

theorem can_iff (lab : Annot.lab s L m p q) (hv : s.mem v A) (hz : s.mem z I)
    (wt : World s b X a V L z E t) (hw : s.mem w a) (vw : View s b z v w) :
    Can s b X a V L m v q z x ↔ ∃ d, Cons s b X a w x d ∧ Sat s t m d q := by
  refine ⟨?_,fun ⟨d,pw,e⟩ => ⟨E,t,w,d,wt,hw,vw,pw,e⟩⟩
  rintro ⟨E',t',w',d,wt',hw',vw',pw,e⟩
  obtain rfl := r.factors.1.2 _ _ _ hz wt.1 wt'.1
  obtain rfl := r.view_unique hv hz hw hw' vw vw'
  exact ⟨d,pw,(typed_unique r.mod r.sy r.au r.lab wt'.2 wt.2 _ _ _ lab _ pw.1).mp e⟩

theorem push_base (hv : s.mem v A) :
    ∃ f d, Cons s b F A v f d := by
  have val := (r.af _).mp hv
  obtain ⟨g,hg⟩ := val.2.1 _ (Shift.nz r.sy)
  exact ⟨g,r.af.pushVal r.mod r.sy hv (val.typed r.mod hg).2⟩

theorem uniform_ex (hm : (store s b).env m) (hk : (store s b).num k)
    (lab : Annot.lab s L (put s k m) p q)
    (u : Uniform s b I G X V A a L (put s k m) q) :
    Uniform s b I G X V A a L m (Shift.annEx s k q) := by
  intro v hv
  obtain ⟨g,d,pd⟩ := r.push_base hv
  obtain ⟨J,hJ,loc⟩ := u d pd.1
  refine ⟨J,hJ,?_⟩
  intro z z' E E' t t' w w' hz hz' e wt wt' hw hw' near
  refine ((wt.2.2.2.2.2 _ _ _ _ hm hk lab).2 _ hw).trans
    (Iff.trans ⟨?_,?_⟩ ((wt'.2.2.2.2.2 _ _ _ _ hm hk lab).2 _ hw').symm)
  · rintro ⟨x,y,hx,py,truth⟩
    obtain ⟨y',py'⟩ := r.au.pushVal (r := s.zero) (t := s.zero) (l := s.zero) r.mod r.sy hw' hx
    exact ⟨x,y',hx,py',(loc _ _ _ _ _ _ _ _ hz hz' e wt wt' py.1 py'.1
      (Los.near_push r.sy r.au near pd py py')).mp truth⟩
  · rintro ⟨x,y',hx,py',truth⟩
    obtain ⟨y,py⟩ := r.au.pushVal (r := s.zero) (t := s.zero) (l := s.zero) r.mod r.sy hw hx
    exact ⟨x,y,hx,py,(loc _ _ _ _ _ _ _ _ hz hz' e wt wt' py.1 py'.1
      (Los.near_push r.sy r.au near pd py py')).mpr truth⟩

set_option maxHeartbeats 2000000 in
theorem pick_ex (lab : Annot.lab s L m p q) (u : Uniform s b I G X V A a L m q)
    (hv : s.mem v A) :
    ∃ f, s.mem f F ∧ ∀ i x, s.mem i I → Graph s f i x →
      (∃ y, s.mem y X ∧ Can s b X a V L m v q i y) → Can s b X a V L m v q i x := by
  obtain ⟨g,d,pd⟩ := r.push_base hv
  obtain ⟨J,hJ,loc⟩ := u d pd.1
  have h : Models s := r.mod
  refine r.pickLocal (Can s b X a V L m v q) (by intro D; separate_fo h) hJ ?_
  intro z z' x hz hz' e hx
  obtain ⟨E,t,wt⟩ := r.world hz
  obtain ⟨E',t',wt'⟩ := r.world hz'
  obtain ⟨w,hw,vw⟩ := r.view hv hz
  obtain ⟨w',hw',vw'⟩ := r.view hv hz'
  have near := near_base r.af hv vw vw'
  refine (r.can_iff lab hv hz wt hw vw).trans
    (Iff.trans ⟨?_,?_⟩ (r.can_iff lab hv hz' wt' hw' vw').symm)
  · rintro ⟨y,py,truth⟩
    obtain ⟨y',py'⟩ := r.au.pushVal (r := s.zero) (t := s.zero) (l := s.zero) h r.sy hw' hx
    exact ⟨y',py',(loc _ _ _ _ _ _ _ _ hz hz' e wt wt' py.1 py'.1
      (Los.near_push r.sy r.au near pd py py')).mp truth⟩
  · rintro ⟨y',py',truth⟩
    obtain ⟨y,py⟩ := r.au.pushVal (r := s.zero) (t := s.zero) (l := s.zero) h r.sy hw hx
    exact ⟨y,py,(loc _ _ _ _ _ _ _ _ hz hz' e wt wt' py.1 py'.1
      (Los.near_push r.sy r.au near pd py py')).mpr truth⟩

theorem transfer_ex (hm : (store s b).env m) (hk : (store s b).num k)
    (lab : Annot.lab s L (put s k m) p q) (u : Uniform s b I G X V A a L (put s k m) q)
    (tr : Transfer s b U X V P A a C L T (put s k m) q) :
    Transfer s b U X V P A a C L T m (Shift.annEx s k q) := by
  intro v d hv hd vd
  obtain ⟨le,ev⟩ := r.ev.2.2.2.2 _ _ _ _ hm hk lab
  refine (ev _ hd).trans ⟨?_,?_⟩
  · rintro ⟨Y,d',hy,py,truth⟩
    obtain ⟨g,hg,gy⟩ := r.pickRep hy
    obtain ⟨v',pg⟩ := r.af.pushVal (r := s.zero) (t := s.zero) (l := s.zero) r.mod r.sy hv hg
    have vd' : Projects s b P v' d' := align_push r.sy r.af r.aq vd gy pg py
    obtain ⟨D,hD,ed⟩ := (tr _ _ pg.1 py.1 vd').mp truth
    refine ⟨D,hD,?_⟩
    intro z hzD
    have hz := r.ultra.1.2.1 _ hD _ hzD
    obtain ⟨E,t,wt⟩ := r.world hz
    obtain ⟨w,hw,vw⟩ := r.view hv hz
    obtain ⟨x,gx⟩ := (r.family _ hg).1 _ hz
    have hx := (MapInto.entry r.mod (r.maps _ hg) gx).2
    obtain ⟨w',px⟩ := r.au.pushVal (r := s.zero) (t := s.zero) (l := s.zero) r.mod r.sy hw hx
    have vw' : View s b z v' w' := align_push r.sy r.af r.au vw gx pg px
    exact (r.event le hv hz wt hw vw).mpr
      (((wt.2.2.2.2.2 _ _ _ _ hm hk lab).2 _ hw).mpr
        ⟨x,w',hx,px,(r.event lab pg.1 hz wt px.1 vw').mp (ed z hzD)⟩)
  · rintro ⟨D,hD,ed⟩
    obtain ⟨g,hg,pick⟩ := r.pick_ex lab u hv
    obtain ⟨Y,hy,gy⟩ := r.project hg
    obtain ⟨v',pg⟩ := r.af.pushVal (r := s.zero) (t := s.zero) (l := s.zero) r.mod r.sy hv hg
    obtain ⟨d',py⟩ := r.aq.pushVal (r := s.zero) (t := s.zero) (l := s.zero) r.mod r.sy hd hy
    have vd' : Projects s b P v' d' := align_push r.sy r.af r.aq vd gy pg py
    refine ⟨Y,d',hy,py,(tr _ _ pg.1 py.1 vd').mpr ⟨D,hD,?_⟩⟩
    intro z hzD
    have hz := r.ultra.1.2.1 _ hD _ hzD
    obtain ⟨E,t,w,wt,hw,vw,truth⟩ := ed z hzD
    obtain ⟨x,w',hx,px,sat⟩ := ((wt.2.2.2.2.2 _ _ _ _ hm hk lab).2 _ hw).mp truth
    obtain ⟨y,gy'⟩ := (r.family _ hg).1 _ hz
    obtain ⟨E',t',w₂,w₃,wt',hw₂,vw₂,pw₃,sat'⟩ :=
      pick z y hz gy' ⟨x,hx,E,t,w,w',wt,hw,vw,px,sat⟩
    have vw₃ : View s b z v' w₃ := align_push r.sy r.af r.au vw₂ gy' pg pw₃
    exact ⟨E',t',w₃,wt',pw₃.1,vw₃,sat'⟩
end Frame
end ZF.Code.Los
