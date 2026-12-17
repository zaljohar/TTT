import ZF.OrbitMatchChoice

/-! Orbit signatures. The set of stabilizers represented by one orbit
    is unchanged on passing to an orbit with a common stabilizer. -/
namespace ZF.Orbit
open Tower Stage
variable {M : Type} (s : Str M)

def Realizes (G A U H : M) : Prop :=
  Sub s H G ∧ ∃ x, s.mem x U ∧ ∀ g, s.mem g G → (s.mem g H ↔ act s A g x x)

def Signature (G A U V : M) : Prop :=
  ∀ H, s.mem H V ↔ Realizes s G A U H

def Chosen (G A K U H : M) : Prop :=
  ∃ V, Signature s G A U V ∧ Graph s K V H

def Selector (G K : M) : Prop :=
  ∀ V, (∀ H, s.mem H V → Sub s H G) → (∃ H, s.mem H V) →
    ∃ H, s.mem H V ∧ ∀ L, Graph s K V L ↔ L = H

variable {s} {G X Y A B D E U V H K x y a b : M}

lemma conjugate {g i j m k : M}
    (pg : Perm s X A g) (pi : Perm s X A i) (pj : Perm s X A j) (pk : Perm s X A k)
    (inv : Inverse s X A g i) (gj : Product s X A g j m) (mi : Product s X A m i k)
    (hx : s.mem x X) (ha : s.mem a X) (gx : act s A g x a) :
    act s A j a a ↔ act s A k x x := by
  constructor
  · intro ja
    exact mi _ _ _ hx ha hx (gj _ _ _ hx ha ha gx ja) ((inv _ _ hx ha).mp gx)
  · intro kx
    obtain ⟨z,hz,jz⟩ := pj.1 _ ha
    obtain ⟨w,hw,iw⟩ := pi.1 _ hz
    have kw := mi _ _ _ hx hz hw (gj _ _ _ hx ha hz gx jz) iw
    obtain rfl := pk.2.2.1 _ _ _ hx hx hw kx kw
    obtain rfl := pg.2.2.1 _ _ _ hx ha hz gx ((inv _ _ hx hz).mpr iw)
    exact jz

lemma same_move (laws : Synchronous s G X A Y B)
    {g : M} (hg : s.mem g G)
    (hx : s.mem x X) (hy : s.mem y Y) (ha : s.mem a X) (hb : s.mem b Y)
    (st : SameStab s G A B x y) (gx : act s A g x a) (gy : act s B g y b) :
    SameStab s G A B a b := by
  intro j hj
  obtain ⟨i,hi,ix,iy⟩ := laws.2.1 _ hg
  obtain ⟨m,hm,mx,my⟩ := laws.2.2 _ _ hg hj
  obtain ⟨k,hk,kx,ky⟩ := laws.2.2 _ _ hm hi
  have pg := laws.1 _ hg
  have pi := laws.1 _ hi
  have pj := laws.1 _ hj
  have pk := laws.1 _ hk
  exact (conjugate pg.1 pi.1 pj.1 pk.1 ix mx kx hx ha gx).trans
    ((st _ hk).trans (conjugate pg.2 pi.2 pj.2 pk.2 iy my ky hy hb gy).symm)

lemma transfer_stab (laws : Synchronous s G X A Y B)
    (dx : Partition s G X A D) (dy : Partition s G Y B E)
    (du : s.mem U D) (ev : s.mem V E)
    (xu : s.mem x U) (yv : s.mem y V)
    (st : SameStab s G A B x y) (cl : Classes s G Y B E)
    (hu : Realizes s G A U H) : Realizes s G B V H := by
  obtain ⟨sub,a,au,hst⟩ := hu
  obtain ⟨g,hg,gx⟩ := dx.2.2.1 _ _ _ du xu au
  have hy := dy.1 _ ev _ yv
  obtain ⟨b,hb,gy⟩ := (laws.1 _ hg).2.1 _ hy
  obtain ⟨t,ht,ct⟩ := (cl _).mp ev
  have bv := (move_base laws.flip ht ct yv _).mpr ⟨hb,g,hg,gy⟩
  have ht' := same_move laws hg (dx.1 _ du _ xu) hy (dx.1 _ du _ au) hb st gx gy
  exact ⟨sub,b,bv,fun j hj => (hst _ hj).trans (ht' _ hj)⟩

lemma common_stab (hu : Realizes s G A U H) (hv : Realizes s G B V H) :
    ∃ x y, s.mem x U ∧ s.mem y V ∧ SameStab s G A B x y := by
  obtain ⟨_,x,hx,sx⟩ := hu
  obtain ⟨_,y,hy,sy⟩ := hv
  exact ⟨x,y,hx,hy,fun g hg => (sx g hg).symm.trans (sy g hg)⟩

lemma signature (h : Models s) (G A U : M) : ∃ W, Signature s G A U W := by
  obtain ⟨P,hP⟩ := h.power G
  obtain ⟨W,hW⟩ : ∃ W, ∀ H, s.mem H W ↔ s.mem H P ∧ Realizes s G A U H := by
    separate_fo h
  exact ⟨W,fun H => (hW _).trans ⟨And.right,fun e => ⟨(hP H).mpr e.1,e⟩⟩⟩

lemma selector (h : Models s) (G : M) : ∃ K, Selector s G K := by
  obtain ⟨P,hP⟩ := h.power G
  obtain ⟨Q,hQ⟩ := h.power P
  obtain ⟨K,hK⟩ := h.choice Q
  exact ⟨K,fun V vsub => hK _ ((hQ _).mpr (fun H hH => (hP _).mpr (vsub _ hH)))⟩

lemma canonical (h : Models s) (laws : Synchronous s G X A Y B)
    (ng : ∃ g, s.mem g G) (dx : Classes s G X A D)
    (sel : Selector s G K) (du : s.mem U D) :
    ∃ H, Realizes s G A U H ∧ ∀ L, Chosen s G A K U L ↔ L = H := by
  obtain ⟨x,hx,cx⟩ := (dx _).mp du
  have xu := (cx x).mpr ⟨hx,fix laws ng hx⟩
  obtain ⟨H,hH⟩ : ∃ H, ∀ g, s.mem g H ↔ s.mem g G ∧ act s A g x x := by separate_fo h
  have real : Realizes s G A U H :=
    ⟨fun g e => ((hH g).mp e).1,x,xu,fun g hg => (hH g).trans ⟨And.right,fun a => ⟨hg,a⟩⟩⟩
  obtain ⟨W,hW⟩ := signature h G A U
  obtain ⟨H',h',choose⟩ := sel W (fun _ e => ((hW _).mp e).1) ⟨H,(hW H).mpr real⟩
  refine ⟨H',(hW _).mp h',fun L => ⟨?_,fun eq => ⟨W,hW,(choose _).mpr eq⟩⟩⟩
  rintro ⟨W',hw',hq⟩
  have e := h.ext (a := W') (b := W) (fun a => (hw' _).trans (hW _).symm)
  subst W'
  exact (choose _).mp hq

lemma same_choice (laws : Synchronous s G X A Y B) (ng : ∃ g, s.mem g G)
    (h : Models s) (dx : Classes s G X A D) (dy : Classes s G Y B E)
    (du : s.mem U D) (ev : s.mem V E) (hu : Realizes s G A U H)
    (hv : Realizes s G B V H) (cu : Chosen s G A K U H) :
    Chosen s G B K V H := by
  obtain ⟨x,y,hx,hy,st⟩ := common_stab hu hv
  obtain ⟨W,hW,chosen⟩ := cu
  have px := partition h laws ng dx
  have py := partition h laws.flip ng dy
  refine ⟨W,fun J => (hW _).trans ⟨?_,?_⟩,chosen⟩
  · exact transfer_stab laws px py du ev hx hy st dy
  · exact transfer_stab laws.flip py px ev du hy hx (fun g hg => (st _ hg).symm) dx

end ZF.Orbit
