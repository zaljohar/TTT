import ZF.Route
import ZF.TowerLifts
import ZF.OrbitRanks

/-!
# Restoring a finite selection, from right to left

A node records a labelled rank and a normalized coordinate W → X. The
interval relation t must work for every possible right node at b. The
left node may depend on that node. In the application the nodes are
given by profiles containing all labels up to the indicated label.

A stronger induction invariant lets us avoid cardinal subtraction.
The entire remaining chain can start at *any* equivariantly isomorphic
copy of its first rank, with the given normalization. Moving to the
previous selected label costs a single direct image.
-/
namespace ZF.Restore
open Stage Tower Orbit Code
variable {M : Type} (s : Str M)

def Node (L a X A p : M) := Graph s L a (s.pair X (s.pair A p))

def Square (W X Y p : M) (Z q e t : M) :=
  ∀ x y u v z, s.mem x W → s.mem y W → s.mem u X → s.mem v Y → s.mem z Z →
    Graph s p x u → Graph s q y z → Graph s e v z → (Graph s t x y ↔ s.mem u v)

def Interval (W G S L a b t : M) :=
  ∀ Z C q, Node s L b Z C q → ∃ X A p Y B e, Node s L a X A p ∧
    Tower.Next s G S X A Y B ∧ Isomorphism s G Y B Z C e ∧ Square s W X Y p Z q e t

def Network (W G S L : M) :=
  Support.Basis s G S ∧
  (∀ a, Num s a → ∃ X A p, Node s L a X A p) ∧
  (∀ a X A p, Node s L a X A p → Action s G S X A ∧ Fixed s G S X A ∧ Bij s W X p) ∧
  ∀ a b, Num s a → Num s b → s.mem a b → (a ≠ s.zero ∨ Succ s a b) →
    ∃ t, Interval s W G S L a b t

def Align (W U X p j r : M) :=
  ∀ x u z, s.mem x W → s.mem u U → s.mem z X → Graph s r x u →
    Graph s j u z → Graph s p x z

variable {s} {W U X Y Z A B C p q r j G : M}

lemma align (h : Models s) (hp : Bij s W X p) (hj : Bij s U X j) :
    ∃ r, Bij s W U r ∧ Align s W U X p j r := by
  obtain ⟨K,hK⟩ := TreeRec.pairBox h W U
  obtain ⟨r,hr⟩ : ∃ r, ∀ t, s.mem t r ↔ s.mem t K ∧
    ∃ x u z, t = s.pair x u ∧ s.mem z X ∧ Graph s p x z ∧ Graph s j u z := by separate_fo h
  have spec (x u : M) (hx : s.mem x W) (hu : s.mem u U) :
      Graph s r x u ↔ ∃ z, s.mem z X ∧ Graph s p x z ∧ Graph s j u z := by
    refine (hr _).trans ⟨?_,?_⟩
    · rintro ⟨_,_,_,z,e,a⟩
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
      exact ⟨z,a⟩
    · rintro ⟨z,a⟩
      exact ⟨hK _ _ hx hu,x,u,z,rfl,a⟩
  refine ⟨r,⟨?_,?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨z,hz,xz⟩ := hp.1 _ hx
    obtain ⟨u,hu,uz⟩ := hj.2.1 _ hz
    exact ⟨u,hu,(spec _ _ hx hu).mpr ⟨z,hz,xz,uz⟩⟩
  · intro u hu
    obtain ⟨z,hz,uz⟩ := hj.1 _ hu
    obtain ⟨x,hx,xz⟩ := hp.2.1 _ hz
    exact ⟨x,hx,(spec _ _ hx hu).mpr ⟨z,hz,xz,uz⟩⟩
  · intro x u v hx hu hv xu xv
    obtain ⟨z,hz,xz,uz⟩ := (spec _ _ hx hu).mp xu
    obtain ⟨w,hw,xw,vw⟩ := (spec _ _ hx hv).mp xv
    obtain rfl := hp.2.2.1 _ _ _ hx hz hw xz xw
    exact hj.2.2.2 _ _ _ hu hv hz uz vw
  · intro x y u hx hy hu xu yu
    obtain ⟨z,hz,xz,uz⟩ := (spec _ _ hx hu).mp xu
    obtain ⟨w,hw,yw,uw⟩ := (spec _ _ hy hu).mp yu
    obtain rfl := hj.2.2.1 _ _ _ hu hz hw uz uw
    exact hp.2.2.2 _ _ _ hx hy hz xz yw
  · intro x u z hx hu hz xu uz
    obtain ⟨w,hw,xw,uw⟩ := (spec _ _ hx hu).mp xu
    obtain rfl := hj.2.2.1 _ _ _ hu hz hw uz uw
    exact xw

def Follows (s : Str M) (X Y Z p q r : M) :=
  ∀ x y z, s.mem x X → s.mem y Y → s.mem z Z →
    Graph s p x y → Graph s q y z → Graph s r x z

lemma comp (h : Models s) (hp : Bij s X Y p) (hq : Bij s Y Z q) :
    ∃ r, CleanBij s X Z r ∧ Follows s X Y Z p q r := by
  obtain ⟨K,hK⟩ := TreeRec.pairBox h X Z
  obtain ⟨r,hr⟩ : ∃ r, ∀ t, s.mem t r ↔ s.mem t K ∧
    ∃ x z y, t = s.pair x z ∧ s.mem x X ∧ s.mem z Z ∧ s.mem y Y ∧
      Graph s p x y ∧ Graph s q y z := by separate_fo h
  have ent (x z : M) (e : Graph s r x z) :
      ∃ y, s.mem y Y ∧ Graph s p x y ∧ Graph s q y z := by
    obtain ⟨_,_,_,y,eq,_,_,a⟩ := (hr _).mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact ⟨y,a⟩
  have applyr : Follows s X Y Z p q r :=
    fun x y z hx hy hz xy yz => (hr _).mpr ⟨hK _ _ hx hz,x,z,y,rfl,hx,hz,hy,xy,yz⟩
  refine ⟨r,⟨⟨?_,?_,?_,?_⟩,?_⟩,applyr⟩
  · intro x hx
    obtain ⟨y,hy,xy⟩ := hp.1 _ hx
    obtain ⟨z,hz,yz⟩ := hq.1 _ hy
    exact ⟨z,hz,applyr _ _ _ hx hy hz xy yz⟩
  · intro z hz
    obtain ⟨y,hy,yz⟩ := hq.2.1 _ hz
    obtain ⟨x,hx,xy⟩ := hp.2.1 _ hy
    exact ⟨x,hx,applyr _ _ _ hx hy hz xy yz⟩
  · intro x z w hx hz hw xz xw
    obtain ⟨y,hy,xy,yz⟩ := ent _ _ xz
    obtain ⟨v,hv,xv,vw⟩ := ent _ _ xw
    obtain rfl := hp.2.2.1 _ _ _ hx hy hv xy xv
    exact hq.2.2.1 _ _ _ hy hz hw yz vw
  · intro x w z hx hw hz xz wz
    obtain ⟨y,hy,xy,yz⟩ := ent _ _ xz
    obtain ⟨v,hv,wv,vz⟩ := ent _ _ wz
    obtain rfl := hq.2.2.2 _ _ _ hy hv hz yz vz
    exact hp.2.2.2 _ _ _ hx hw hy xy wv
  · intro t ht
    obtain ⟨_,x,z,_,e,hx,hz,_⟩ := (hr _).mp ht
    exact ⟨x,z,e,hx,hz⟩

lemma compIso (h : Models s) (hp : Isomorphism s G X A Y B p)
    (hq : Isomorphism s G Y B Z C q) :
    ∃ r, Isomorphism s G X A Z C r ∧ Follows s X Y Z p q r := by
  obtain ⟨r,⟨bi,cl⟩,fol⟩ := comp h hp.2.1 hq.2.1
  refine ⟨r,⟨cl,bi,?_⟩,fol⟩
  intro g x u z w hg hx hu hz hw xz uw
  obtain ⟨y,hy,xy⟩ := hp.2.1.1 _ hx
  obtain ⟨v,hv,uv⟩ := hp.2.1.1 _ hu
  obtain ⟨a,ha,ya⟩ := hq.2.1.1 _ hy
  obtain ⟨b,hb,vb⟩ := hq.2.1.1 _ hv
  obtain rfl := bi.2.2.1 _ _ _ hx hz ha xz (fol _ _ _ hx hy ha xy ya)
  obtain rfl := bi.2.2.1 _ _ _ hu hw hb uw (fol _ _ _ hu hv hb uv vb)
  exact (hp.2.2 _ _ _ _ _ hg hx hu hy hv xy uv).trans
    (hq.2.2 _ _ _ _ _ hg hy hv hz hw ya vb)

lemma reflIso (h : Models s) (G X A : M) : ∃ p, Isomorphism s G X A X A p := by
  obtain ⟨K,hK⟩ := TreeRec.pairBox h X X
  obtain ⟨p,hp⟩ : ∃ p, ∀ t, s.mem t p ↔ s.mem t K ∧
      ∃ x, t = s.pair x x ∧ s.mem x X := by separate_fo h
  have eq (x y : M) (e : Graph s p x y) : x = y := by
    obtain ⟨_,z,hz,_⟩ := (hp _).mp e
    obtain ⟨a,b⟩ := h.pair_inj.mp hz
    exact a.trans b.symm
  have on (x : M) (hx : s.mem x X) := (hp _).mpr ⟨hK x x hx hx,x,rfl,hx⟩
  refine ⟨p,?_,⟨fun x hx => ⟨x,hx,on x hx⟩,fun x hx => ⟨x,hx,on x hx⟩,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨_,x,e,hx⟩ := (hp _).mp hz
    exact ⟨x,x,e,hx,hx⟩
  · exact fun x y z _ _ _ xy xz => (eq _ _ xy).symm.trans (eq _ _ xz)
  · exact fun x y z _ _ _ xz yz => (eq _ _ xz).trans (eq _ _ yz).symm
  · intro g x u y v _ _ _ _ _ xy uv
    rw [eq _ _ xy,eq _ _ uv]

end ZF.Restore
