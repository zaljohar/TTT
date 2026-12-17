import ZF.RadiusBase
import ZF.OrbitRanks

/-! Subgroups and supports inside a model of ZFC. The group elements are
the actual graphs of automorphisms. Products are read in action order. -/
namespace ZF.Stab
open Stage Ray Tower Orbit
variable {M : Type} (s : Str M)

def Mul (a b c : M) := ∀ x y z, Graph s a x y → Graph s b y z → Graph s c x z
def Inv (a b : M) := ∀ x y, Graph s a x y ↔ Graph s b y x
def Subgroup (G H : M) :=
  Tower.Sub s H G ∧
  (∀ a b, s.mem a H → s.mem b G → Inv s a b → s.mem b H) ∧
  (∀ a b c, s.mem a H → s.mem b H → s.mem c G → Mul s a b c → s.mem c H)
def Sup (G H F : M) := ∀ g, s.mem g G → Fixes s g F → s.mem g H
def Stable (H F : M) := ∀ g x y, s.mem g H → s.mem x F → Graph s g x y → s.mem y F

variable {s} {G W E A H X B F a b c : M}

lemma mul (h : Models s) (ag : Automorphisms s W E G A) (ha : s.mem a G)
    (hb : s.mem b G) : ∃ c, s.mem c G ∧ Mul s a b c := by
  obtain ⟨c,hc,j⟩ := ((ag.1 _).mp ha).compose h ((ag.1 _).mp hb)
  exact ⟨c,(ag.1 _).mpr hc,fun x y z xy yz => (j x z).mpr ⟨y,xy,yz⟩⟩

lemma inv (h : Models s) (ag : Automorphisms s W E G A) (ha : s.mem a G) :
    ∃ b, s.mem b G ∧ Inv s a b := by
  obtain ⟨b,hb⟩ := reverse_data h a
  exact ⟨b,(ag.1 _).mpr (((ag.1 _).mp ha).reverse h hb),fun x y => (hb.2 _ _).symm⟩

lemma Mul.act (m : Mul s a b c) (ag : Automorphisms s W E G A) (hc : s.mem c G) :
    Tower.Product s W A a b c := by
  intro x y z _ _ _ xy yz
  exact (ag.2 _ _ _).mpr ⟨hc,m _ _ _ ((ag.2 _ _ _).mp xy).2 ((ag.2 _ _ _).mp yz).2⟩

lemma Inv.act (i : Inv s a b) (ag : Automorphisms s W E G A)
    (ha : s.mem a G) (hb : s.mem b G) : Inverse s W A a b := by
  intro x y _ _
  rw [ag.2,ag.2,and_iff_right ha,and_iff_right hb]
  exact i _ _

lemma subgroup {x : M} (ag : Automorphisms s W E G A) (ih : Inherited s G W A X B)
    (hx : s.mem x X) (sub : Tower.Sub s H G)
    (he : ∀ g, s.mem g G → (s.mem g H ↔ act s B g x x)) : Subgroup s G H := by
  refine ⟨sub,?_,?_⟩
  · intro g j hg hj i
    have gg := sub _ hg
    exact (he _ hj).mpr ((ih.2.1 _ _ gg hj (i.act ag gg hj) _ _ hx hx).mp ((he _ gg).mp hg))
  · intro g j k hg hj hk m
    have gg := sub _ hg
    have jj := sub _ hj
    exact (he _ hk).mpr (ih.2.2 _ _ _ gg jj hk (m.act ag hk) _ _ _ hx hx hx
      ((he _ gg).mp hg) ((he _ jj).mp hj))

lemma agree (h : Models s) (ag : Automorphisms s W E G A) (sg : Subgroup s G H)
    (su : Sup s G H F) (ha : s.mem a H) (hb : s.mem b G)
    (same : ∀ x, s.mem x F → ∃ y, Graph s a x y ∧ Graph s b x y) : s.mem b H := by
  obtain ⟨j,hj,ij⟩ := inv h ag (sg.1 _ ha)
  obtain ⟨k,hk,m⟩ := mul h ag hb hj
  have kh : s.mem k H := by
    apply su _ hk
    intro x hx
    obtain ⟨y,ay,by'⟩ := same _ hx
    exact m _ _ _ by' ((ij _ _).mp ay)
  apply sg.2.2 _ _ _ kh ha hb
  intro x y z xy yz
  obtain ⟨t,xt⟩ := ((ag.1 _).mp hb).2.1 x (((ag.1 _).mp hk).entry h xy).1
  obtain ⟨u,tu⟩ := ((ag.1 _).mp hj).2.1 t (((ag.1 _).mp hb).entry h xt).2.1
  obtain rfl := (((ag.1 _).mp hk).2.2.2 _ _ _ _ xy (m _ _ _ xt tu)).1.mp rfl
  obtain rfl := (((ag.1 _).mp (sg.1 _ ha)).2.2.2 _ _ _ _ yz ((ij _ _).mpr tu)).1.mp rfl
  exact xt

lemma identity (h : Models s) (ag : Automorphisms s W E G A) :
    ∃ a, s.mem a G ∧ Fixes s a W := by
  obtain ⟨g,hg⟩ := identity_member h ag
  obtain ⟨j,hj,ij⟩ := inv h ag hg
  obtain ⟨a,ha,m⟩ := mul h ag hg hj
  refine ⟨a,ha,?_⟩
  intro x hx
  obtain ⟨y,xy⟩ := ((ag.1 _).mp hg).2.1 x hx
  exact m _ _ _ xy ((ij _ _).mp xy)

end ZF.Stab
