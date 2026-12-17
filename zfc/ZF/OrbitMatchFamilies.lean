import ZF.OrbitMatch

/-! Internal orbit sets and simultaneous selection of the matched points. -/
namespace ZF.Orbit
open Tower Stage
variable {M : Type} (s : Str M)

def ClassOf (G X A x U : M) : Prop :=
  ∀ z, s.mem z U ↔ s.mem z X ∧ ∃ g, s.mem g G ∧ act s A g x z

def Classes (G X A D : M) : Prop :=
  ∀ U, s.mem U D ↔ ∃ x, s.mem x X ∧ ClassOf s G X A x U

def Partition (G X A D : M) : Prop :=
  (∀ U, s.mem U D → Sub s U X) ∧
  (∀ x, s.mem x X → ∃ U, s.mem U D ∧ s.mem x U) ∧
  (∀ U x y, s.mem U D → s.mem x U → s.mem y U → ∃ g, s.mem g G ∧ act s A g x y) ∧
  (∀ U V x y g, s.mem U D → s.mem V D → s.mem x U → s.mem y V →
    s.mem g G → act s A g x y → U = V)

def Correspond (G A B D E p : M) : Prop :=
  Bij s D E p ∧
  ∀ U V, s.mem U D → s.mem V E → Graph s p U V →
    ∃ x y, s.mem x U ∧ s.mem y V ∧ SameStab s G A B x y

def Candidate (G A B U V W : M) : Prop :=
  ∀ z, s.mem z W ↔ ∃ x y, z = s.pair x y ∧ s.mem x U ∧ s.mem y V ∧ SameStab s G A B x y

def Pick (G A B D E p K U V x y : M) : Prop :=
  s.mem U D ∧ s.mem V E ∧ Graph s p U V ∧
  ∃ W, Candidate s G A B U V W ∧ Graph s K W (s.pair x y)

def OnPairs (G A B D E p K : M) : Prop :=
  (∀ U V, s.mem U D → s.mem V E → Graph s p U V → ∃ x y, Pick s G A B D E p K U V x y) ∧
  (∀ U V x y, Pick s G A B D E p K U V x y →
    s.mem x U ∧ s.mem y V ∧ SameStab s G A B x y) ∧
  (∀ U V x y x' y', Pick s G A B D E p K U V x y →
    Pick s G A B D E p K U V x' y' → x = x' ∧ y = y')

variable {s} {G X A Y B D E p : M}

lemma class_exists (h : Models s) (G X A x : M) : ∃ U, ClassOf s G X A x U := by
  unfold ClassOf
  separate_fo h

lemma classes (h : Models s) (G X A : M) : ∃ D, Classes s G X A D := by
  obtain ⟨P,hP⟩ := h.power X
  obtain ⟨D,hD⟩ : ∃ D, ∀ U, s.mem U D ↔ s.mem U P ∧
    ∃ x, s.mem x X ∧ ClassOf s G X A x U := by separate_fo h
  refine ⟨D,fun U => (hD _).trans ⟨And.right,?_⟩⟩
  rintro ⟨x,hx,cl⟩
  exact ⟨(hP U).mpr (fun z hz => ((cl _).mp hz).1),x,hx,cl⟩

lemma fix (laws : Synchronous s G X A Y B) (ng : ∃ g, s.mem g G)
    {x : M} (hx : s.mem x X) : ∃ g, s.mem g G ∧ act s A g x x := by
  obtain ⟨g,hg⟩ := ng
  obtain ⟨z,hz,m⟩ := (laws.1 _ hg).1.1 _ hx
  obtain ⟨j,hj,inv,_⟩ := laws.2.1 _ hg
  obtain ⟨k,hk,mul,_⟩ := laws.2.2 _ _ hg hj
  exact ⟨k,hk,mul _ _ _ hx hz hx m ((inv _ _ hx hz).mp m)⟩

lemma move_base (laws : Synchronous s G X A Y B)
    {x U y : M} (hx : s.mem x X) (cl : ClassOf s G X A x U)
    (hy : s.mem y U) : ClassOf s G X A y U := by
  obtain ⟨hyX,g,hg,gy⟩ := (cl _).mp hy
  intro z
  rw [cl]
  apply and_congr_right
  intro hz
  constructor
  · rintro ⟨j,hj,jz⟩
    obtain ⟨l,hl,inv,_⟩ := laws.2.1 _ hg
    obtain ⟨k,hk,mul,_⟩ := laws.2.2 _ _ hl hj
    exact ⟨k,hk,mul _ _ _ hyX hx hz ((inv _ _ hx hyX).mp gy) jz⟩
  · rintro ⟨j,hj,jz⟩
    obtain ⟨k,hk,mul,_⟩ := laws.2.2 _ _ hg hj
    exact ⟨k,hk,mul _ _ _ hx hyX hz gy jz⟩

lemma partition (h : Models s) (laws : Synchronous s G X A Y B)
    (ng : ∃ g, s.mem g G) (hd : Classes s G X A D) : Partition s G X A D := by
  have sub : ∀ U, s.mem U D → Sub s U X := by
    intro U hU x hx
    obtain ⟨y,_,hy⟩ := (hd _).mp hU
    exact ((hy _).mp hx).1
  have base : ∀ U x, s.mem U D → s.mem x U → ClassOf s G X A x U := by
    intro U x hU hx
    obtain ⟨y,hy,cl⟩ := (hd _).mp hU
    exact move_base laws hy cl hx
  refine ⟨sub,?_,?_,?_⟩
  · intro x hx
    obtain ⟨U,cl⟩ := class_exists h G X A x
    exact ⟨U,(hd _).mpr ⟨x,hx,cl⟩,(cl _).mpr ⟨hx,fix laws ng hx⟩⟩
  · exact fun U x y hU hx hy => ((base _ _ hU hx y).mp hy).2
  · intro U V x y g hU hV hx hy hg actxy
    have hyU := (base _ _ hU hx _).mpr ⟨sub _ hV _ hy,g,hg,actxy⟩
    exact h.ext fun z => (base _ _ hU hyU z).trans (base _ _ hV hy z).symm

lemma choose (h : Models s) (dx : Partition s G X A D) (dy : Partition s G Y B E)
    (matching : Correspond s G A B D E p) : ∃ K, OnPairs s G A B D E p K := by
  obtain ⟨C,hC⟩ := TreeRec.pairBox h X Y
  obtain ⟨P,hP⟩ := h.power C
  obtain ⟨K,hK⟩ := h.choice P
  have select {U V W : M} (du : s.mem U D) (ev : s.mem V E)
      (uv : Graph s p U V) (cw : Candidate s G A B U V W) :
      ∃ z, s.mem z W ∧ ∀ w, Graph s K W w ↔ w = z := by
    have wp : s.mem W P := by
      apply (hP W).mpr
      intro z hz
      obtain ⟨x,y,rfl,hx,hy,_⟩ := (cw _).mp hz
      exact hC x y (dx.1 _ du _ hx) (dy.1 _ ev _ hy)
    obtain ⟨x,y,hx,hy,st⟩ := matching.2 _ _ du ev uv
    exact hK _ wp ⟨_,(cw _).mpr ⟨x,y,rfl,hx,hy,st⟩⟩
  refine ⟨K,?_,?_,?_⟩
  · intro U V du ev uv
    obtain ⟨W,hW⟩ : ∃ W, ∀ z, s.mem z W ↔ s.mem z C ∧
        ∃ x y, z = s.pair x y ∧ s.mem x U ∧ s.mem y V ∧ SameStab s G A B x y := by
      separate_fo h
    have cw : Candidate s G A B U V W := by
      intro z
      refine (hW z).trans ⟨And.right,?_⟩
      rintro ⟨x,y,rfl,hx,hy,st⟩
      exact ⟨hC x y (dx.1 _ du _ hx) (dy.1 _ ev _ hy),x,y,rfl,hx,hy,st⟩
    obtain ⟨z,hz,sk⟩ := select du ev uv cw
    obtain ⟨x,y,rfl,_⟩ := (cw _).mp hz
    exact ⟨x,y,du,ev,uv,W,cw,(sk _).mpr rfl⟩
  · rintro U V x y ⟨du,ev,uv,W,cw,k⟩
    obtain ⟨z,hz,sk⟩ := select du ev uv cw
    have hi := (sk _).mp k
    subst z
    obtain ⟨a,b,e,hs⟩ := (cw _).mp hz
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact hs
  · rintro U V x y x' y' ⟨du,ev,uv,W,cw,k⟩ ⟨_,_,_,W',cw',k'⟩
    have eq := h.ext (a := W) (b := W') (fun z => (cw z).trans (cw' z).symm)
    subst W'
    obtain ⟨z,_,sk⟩ := select du ev uv cw
    exact h.pair_inj.mp (((sk _).mp k).trans ((sk _).mp k').symm)

end ZF.Orbit
