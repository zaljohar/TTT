import ZF.GraphUp
import ZF.TowerFinite

/-! The actual group of all colour-preserving graph automorphisms as a
set, with its action table. Conjugates are constructed as compositions
with the inverse, including their membership in this very group. -/
namespace ZF.Ray
open Stage

variable {M : Type} (s : Str M)

def Auto (W E g : M) :=
  (∀ z, s.mem z g → ∃ x y, z = s.pair x y ∧ s.mem x W ∧ s.mem y W ∧
    ∀ c, Col s x c ↔ Col s y c) ∧
  (∀ x, s.mem x W → ∃ y, Graph s g x y) ∧
  (∀ y, s.mem y W → ∃ x, Graph s g x y) ∧
  ∀ x y u v, Graph s g x y → Graph s g u v →
    (x = u ↔ y = v) ∧ (Edge s E x u ↔ Edge s E y v)

def Automorphisms (W E G A : M) :=
  (∀ g, s.mem g G ↔ Auto s W E g) ∧
  ∀ g x y, Tower.act s A g x y ↔ s.mem g G ∧ Graph s g x y

variable {s} {N B C F S W E G A R f g j k x y : M}

theorem Auto.entry (ag : Auto s W E g) (h : Models s) (hg : Graph s g x y) :
    s.mem x W ∧ s.mem y W ∧ ∀ c, Col s x c ↔ Col s y c := by
  obtain ⟨u,v,he,rest⟩ := ag.1 _ hg
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp he
  exact rest

theorem Auto.reverse (ag : Auto s W E g) (h : Models s) (r : Reverse s g j) :
    Auto s W E j := by
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,y,rfl,xy⟩ := r.1 z hz
    obtain ⟨hx,hy,hc⟩ := ag.entry h xy
    exact ⟨y,x,rfl,hy,hx,fun c => (hc c).symm⟩
  · intro y hy
    obtain ⟨x,hx⟩ := ag.2.2.1 y hy
    exact ⟨x,(r.2 _ _).mpr hx⟩
  · intro x hx
    obtain ⟨y,hy⟩ := ag.2.1 x hx
    exact ⟨y,(r.2 _ _).mpr hy⟩
  · intro y x v u yx vu
    obtain ⟨eq,ed⟩ := ag.2.2.2 x y u v ((r.2 _ _).mp yx) ((r.2 _ _).mp vu)
    exact ⟨eq.symm,ed.symm⟩

theorem Auto.compose (ag : Auto s W E g) (h : Models s) (aj : Auto s W E j) :
    ∃ k, Auto s W E k ∧ ∀ x z, Graph s k x z ↔ ∃ y, Graph s g x y ∧ Graph s j y z := by
  obtain ⟨D,hD⟩ := TreeRec.pairBox h W W
  obtain ⟨k,hk⟩ : ∃ k, ∀ t, s.mem t k ↔ s.mem t D ∧
    ∃ x y z, t = s.pair x z ∧ Graph s g x y ∧ Graph s j y z := by separate_fo h
  have he (x z : M) : Graph s k x z ↔ ∃ y, Graph s g x y ∧ Graph s j y z := by
    refine (hk _).trans ⟨?_,?_⟩
    · rintro ⟨_,u,y,v,eq,uy,yv⟩
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
      exact ⟨y,uy,yv⟩
    · rintro ⟨y,xy,yz⟩
      exact ⟨hD x z (ag.entry h xy).1 (aj.entry h yz).2.1,x,y,z,rfl,xy,yz⟩
  refine ⟨k,⟨?_,?_,?_,?_⟩,he⟩
  · intro t ht
    obtain ⟨_,x,y,z,rfl,xy,yz⟩ := (hk t).mp ht
    obtain ⟨hx,_,h1⟩ := ag.entry h xy
    obtain ⟨_,hz,h2⟩ := aj.entry h yz
    exact ⟨x,z,rfl,hx,hz,fun c => (h1 c).trans (h2 c)⟩
  · intro x hx
    obtain ⟨y,xy⟩ := ag.2.1 _ hx
    obtain ⟨z,yz⟩ := aj.2.1 _ (ag.entry h xy).2.1
    exact ⟨z,(he _ _).mpr ⟨y,xy,yz⟩⟩
  · intro z hz
    obtain ⟨y,yz⟩ := aj.2.2.1 _ hz
    obtain ⟨x,xy⟩ := ag.2.2.1 _ (aj.entry h yz).1
    exact ⟨x,(he _ _).mpr ⟨y,xy,yz⟩⟩
  · intro x z u w xz uw
    obtain ⟨y,xy,yz⟩ := (he x z).mp xz
    obtain ⟨v,uv,vw⟩ := (he u w).mp uw
    obtain ⟨e1,d1⟩ := ag.2.2.2 _ _ _ _ xy uv
    obtain ⟨e2,d2⟩ := aj.2.2.2 _ _ _ _ yz vw
    exact ⟨e1.trans e2,d1.trans d2⟩

theorem automorphisms (h : Models s) (W E : M) : ∃ G A, Automorphisms s W E G A := by
  obtain ⟨D,hD⟩ := TreeRec.pairBox h W W
  obtain ⟨P,hP⟩ := h.power D
  obtain ⟨G,hG⟩ : ∃ G, ∀ g, s.mem g G ↔ s.mem g P ∧ Auto s W E g := by separate_fo h
  have hg (g : M) : s.mem g G ↔ Auto s W E g := by
    refine (hG _).trans ⟨And.right,fun ha => ⟨(hP _).mpr ?_,ha⟩⟩
    intro t ht
    obtain ⟨x,y,rfl,hx,hy,_⟩ := ha.1 t ht
    exact hD x y hx hy
  obtain ⟨V,hV⟩ := TreeRec.pairBox h G D
  obtain ⟨A,hA⟩ : ∃ A, ∀ t, s.mem t A ↔ s.mem t V ∧
    ∃ g x y, s.mem g G ∧ Graph s g x y ∧ t = s.pair g (s.pair x y) := by separate_fo h
  refine ⟨G,A,hg,fun g x y => (hA _).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,k,u,v,hk,hu,eq⟩
    obtain ⟨rfl,e⟩ := h.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact ⟨hk,hu⟩
  · rintro ⟨hk,hu⟩
    obtain ⟨hx,hy,_⟩ := ((hg g).mp hk).entry h hu
    exact ⟨hV _ _ hk (hD _ _ hx hy),g,x,y,hk,hu,rfl⟩

theorem Automorphisms.permutations (ag : Automorphisms s W E G A) (h : Models s) :
    Tower.Permutations s G W A := by
  refine ⟨?_,?_,?_⟩
  · intro g hg
    have auto := (ag.1 _).mp hg
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      obtain ⟨y,hy⟩ := auto.2.1 x hx
      exact ⟨y,(auto.entry h hy).2.1,(ag.2 _ _ _).mpr ⟨hg,hy⟩⟩
    · intro y hy
      obtain ⟨x,hx⟩ := auto.2.2.1 y hy
      exact ⟨x,(auto.entry h hx).1,(ag.2 _ _ _).mpr ⟨hg,hx⟩⟩
    · intro x y z _ _ _ xy xz
      exact (auto.2.2.2 _ _ _ _ ((ag.2 _ _ _).mp xy).2 ((ag.2 _ _ _).mp xz).2).1.mp rfl
    · intro x y z _ _ _ xz yz
      exact (auto.2.2.2 _ _ _ _ ((ag.2 _ _ _).mp xz).2 ((ag.2 _ _ _).mp yz).2).1.mpr rfl
  · intro g hg
    obtain ⟨j,r⟩ := reverse_data h g
    have hj := (ag.1 j).mpr (((ag.1 g).mp hg).reverse h r)
    refine ⟨j,hj,fun x y _ _ => ?_⟩
    simp only [ag.2,hg,hj,true_and,r.2]
  · intro g j hg hj
    have gu := (ag.1 _).mp hg
    have ju := (ag.1 _).mp hj
    obtain ⟨v,r⟩ := reverse_data h g
    obtain ⟨a,au,ha⟩ := gu.compose h ju
    obtain ⟨k,ku,hk⟩ := au.compose h (gu.reverse h r)
    refine ⟨k,(ag.1 _).mpr ku,?_⟩
    intro x y z w _ _ _ _ xy yz xw
    obtain ⟨u,xu,uw⟩ := (hk _ _).mp ((ag.2 _ _ _).mp xw).2
    have xz := (ha x z).mpr ⟨y,((ag.2 _ _ _).mp xy).2,((ag.2 _ _ _).mp yz).2⟩
    obtain rfl := (au.2.2.2 _ _ _ _ xu xz).1.mp rfl
    exact (ag.2 _ _ _).mpr ⟨hg,(r.2 _ _).mp uw⟩

theorem group (h : Models s) (W E : M) :
    ∃ G A, Automorphisms s W E G A ∧ Tower.Permutations s G W A := by
  obtain ⟨G,A,ag⟩ := automorphisms h W E
  exact ⟨G,A,ag,ag.permutations h⟩

end ZF.Ray
