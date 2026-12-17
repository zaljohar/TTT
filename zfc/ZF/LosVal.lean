import ZF.Support
import ZF.QuotientExt

/-! Assignments of representatives, their projections and their values at a world.
All assignments and selections are sets in the ambient model. -/
namespace ZF.Code.Los
open Stage Product Support
variable {M : Type} (s : Str M)

def Align (b : M) (R : M → M → Prop) (v w : M) :=
  ∀ i f x, (store s b).num i → Get s v i f → Get s w i x → R f x

def View (b z v w : M) := Align s b (fun f x => Graph s f z x) v w
def Projects (b P v w : M) := Align s b (Graph s P) v w

def NearAt (b v z z' w w' : M) :=
  ∀ i x y, (store s b).num i → Get s w i x → Get s w' i y →
    x = y ∨ ∃ f, Get s v i f ∧ Graph s f z x ∧ Graph s f z' y

abbrev Cons (b X a v x w : M) :=
  Push s (store s b) (tables s X s.zero a s.zero s.zero) v x w
abbrev Update (b X a v i x w : M) :=
  Upd (store s b) (tables s X s.zero a s.zero s.zero) v i x w

variable {s} {H b I F Q P U u a A C v w d f x i z z' w' d' : M}

theorem align_push {R : M → M → Prop}
    (sy : Syntax s (store s b) H)
    (af : FullAssignments s b F A) (au : FullAssignments s b u a)
    (vw : Align s b R v w) (fx : R f x)
    {r : M} (pf : Cons s b F A v f r) (px : Cons s b u a w x d) :
    Align s b R r d := by
  intro j g y nj hg hy
  rcases sy.2.2.2.2.2.2.2.2.1 j nj with rfl|⟨k,hk,rfl⟩
  · obtain rfl := ((af r).mp pf.1).2.2 _ _ _ nj hg pf.2.1
    obtain rfl := ((au d).mp px.1).2.2 _ _ _ nj hy px.2.1
    exact fx
  · exact vw _ _ _ hk ((pf.2.2 k g hk).mp hg) ((px.2.2 k y hk).mp hy)

theorem align_update {R : M → M → Prop}
    (af : FullAssignments s b F A) (au : FullAssignments s b u a)
    (vw : Align s b R v w) (fx : R f x)
    {r : M} (pf : Update s b F A v i f r) (px : Update s b u a w i x d) :
    Align s b R r d := by
  intro j g y nj hg hy
  by_cases ji : j = i
  · subst j
    obtain rfl := ((af r).mp pf.1).2.2 _ _ _ nj hg pf.2.1
    obtain rfl := ((au d).mp px.1).2.2 _ _ _ nj hy px.2.1
    exact fx
  · exact vw _ _ _ nj ((pf.2.2 j g nj ji).mp hg) ((px.2.2 j y nj ji).mp hy)

theorem near_push (sy : Syntax s (store s b) H) (au : FullAssignments s b u a)
    (near : NearAt s b v z z' w w')
    {r : M} (pf : Cons s b F A v f r) (px : Cons s b u a w x d)
    (py : Cons s b u a w' x d') : NearAt s b r z z' d d' := by
  intro j y t nj hy ht
  rcases sy.2.2.2.2.2.2.2.2.1 j nj with rfl|⟨k,hk,rfl⟩
  · obtain rfl := ((au d).mp px.1).2.2 _ _ _ nj hy px.2.1
    obtain rfl := ((au d').mp py.1).2.2 _ _ _ nj ht py.2.1
    exact .inl rfl
  · rcases near _ _ _ hk ((px.2.2 k y hk).mp hy) ((py.2.2 k t hk).mp ht) with e|⟨g,hg,e⟩
    · exact .inl e
    · exact .inr ⟨g,(pf.2.2 k g hk).mpr hg,e⟩

theorem near_base (af : FullAssignments s b F A) (hv : s.mem v A)
    (vw : View s b z v w) (vw' : View s b z' v w') : NearAt s b v z z' w w' := by
  intro j y t nj hy ht
  obtain ⟨g,hg⟩ := ((af _).mp hv).2.1 _ nj
  exact .inr ⟨g,hg,vw j g y nj hg hy,vw' j g t nj hg ht⟩

theorem near_update (au : FullAssignments s b u a)
    (near : NearAt s b v z z' w w')
    (px : Update s b u a w i x d) (py : Update s b u a w' i x d') :
    NearAt s b v z z' d d' := by
  intro j y t nj hy ht
  by_cases ji : j = i
  · subst j
    obtain rfl := ((au d).mp px.1).2.2 _ _ _ nj hy px.2.1
    obtain rfl := ((au d').mp py.1).2.2 _ _ _ nj ht py.2.1
    exact .inl rfl
  · exact near _ _ _ nj ((px.2.2 _ _ nj ji).mp hy) ((py.2.2 _ _ nj ji).mp ht)

theorem view_exists (h : Models s) (sy : Syntax s (store s b) H)
    (af : FullAssignments s b F A) (au : FullAssignments s b u a)
    (maps : ∀ f, s.mem f F → MapInto s I u f) (hv : s.mem v A) (hz : s.mem z I) :
    ∃ w, s.mem w a ∧ View s b z v w := by
  have val := (af _).mp hv
  let D := fun i x => ∃ g, Get s v i g ∧ Graph s g z x
  have total : ∀ i, (store s b).num i → ∃ x, s.mem x u ∧ D i x := by
    intro j nj
    obtain ⟨g,hg⟩ := val.2.1 j nj
    have mg := maps _ (val.typed h hg).2
    obtain ⟨y,hy⟩ := mg.1.1 _ hz
    exact ⟨y,(MapInto.entry h mg hy).2,g,hg,hy⟩
  have un : ∀ i x y, (store s b).num i → s.mem x u → s.mem y u → D i x → D i y → x = y := by
    rintro j x y nj _ _ ⟨g,hg,hx⟩ ⟨r,hr,hy⟩
    obtain rfl := val.2.2 _ _ _ nj hg hr
    exact (maps _ (val.typed h hg).2).1.2 _ _ _ hz hx hy
  obtain ⟨t,ht,eq⟩ := au.graph h sy D (by intro B; separate_fo h) total un
  refine ⟨t,ht,?_⟩
  intro j g y nj hg hy
  obtain ⟨_,_,r,hr,e⟩ := (eq _ _).mp hy
  obtain rfl := val.2.2 _ _ _ nj hg hr
  exact e

theorem lift_exists (h : Models s) (sy : Syntax s (store s b) H)
    (af : FullAssignments s b F A) (aq : FullAssignments s b Q C)
    (atom : Atomic s I U F Q P) (hw : s.mem w C) :
    ∃ v, s.mem v A ∧ Projects s b P v w := by
  obtain ⟨K,hK⟩ := h.choice Q
  have val := (aq _).mp hw
  have rep {B : M} (hb : s.mem B Q) :
      ∃ g, s.mem g F ∧ Graph s P g B ∧ ∀ t, Graph s K B t ↔ t = g := by
    obtain ⟨r,hr⟩ := atom.2.2.2.1 _ hb
    obtain ⟨g,hg,e⟩ := hK B hb ⟨r,((atom.2.1.atPair h _ _).mp hr).2.2⟩
    obtain ⟨r',hr',cls⟩ := (atom.1 _).mp hb
    have gf := ((cls _).mp hg).1
    exact ⟨g,gf,(atom.2.1.atPair h _ _).mpr ⟨hb,gf,hg⟩,e⟩
  let D := fun i g => ∃ B, Get s w i B ∧ Graph s K B g
  have total : ∀ i, (store s b).num i → ∃ g, s.mem g F ∧ D i g := by
    intro j nj
    obtain ⟨B,hb⟩ := val.2.1 j nj
    obtain ⟨g,gf,_,e⟩ := rep (val.typed h hb).2
    exact ⟨g,gf,B,hb,(e _).mpr rfl⟩
  have un : ∀ i x y, (store s b).num i → s.mem x F → s.mem y F → D i x → D i y → x = y := by
    rintro j x y nj _ _ ⟨B,hb,hx⟩ ⟨R,hr,hy⟩
    obtain rfl := val.2.2 _ _ _ nj hb hr
    obtain ⟨_,_,_,e⟩ := rep (val.typed h hb).2
    exact ((e _).mp hx).trans ((e _).mp hy).symm
  obtain ⟨v,hv,eq⟩ := af.graph h sy D (by intro B; separate_fo h) total un
  refine ⟨v,hv,?_⟩
  intro j g B nj hg hb
  obtain ⟨_,_,R,hr,e⟩ := (eq _ _).mp hg
  obtain rfl := val.2.2 _ _ _ nj hb hr
  obtain ⟨r,_,p,t⟩ := rep (val.typed h hb).2
  obtain rfl := (t _).mp e
  exact p

end ZF.Code.Los
