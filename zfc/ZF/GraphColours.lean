import ZF.GraphBuild
import ZF.GraphReverse

/-! Relation between colours on the two sides of the upward isomorphism. -/
namespace ZF.Ray
open Stage
variable {M : Type} (s : Str M)

/-- The ray is fixed. At the next level the default colour is the unique
possible target. Distinct bottom colours can have the same target. -/
def UpColour (a b : M) :=
  ∃ i k l, At s a i k ∧ Succ s k l ∧ b = Base s i l

def UpRelation (C R : M) :=
  ∀ t, s.mem t R ↔ ∃ a b, s.mem a C ∧ s.mem b C ∧ UpColour s a b ∧ t = s.pair a b

def Position (x i k : M) := ∃ a, Col s x a ∧ At s a i k
def Positive (x : M) := ∃ i k, Position s x i k ∧ k ≠ s.zero

/-- A set-coded bijection of W onto its positive-level vertices. The
third condition states both preservation and reflection of edges. -/
def UpIso (W E g : M) :=
  (∀ z, s.mem z g → ∃ x y, z = s.pair x y ∧ s.mem x W ∧ s.mem y W) ∧
  (∀ x y i k, Graph s g x y → Position s x i k →
    ∃ l, Succ s k l ∧ Position s y i l) ∧
  (∀ x y u v, Graph s g x y → Graph s g u v →
    (x = u ↔ y = v) ∧ (Edge s E x u ↔ Edge s E y v)) ∧
  (∀ x, s.mem x W → ∃ y, Graph s g x y) ∧
  (∀ y, (∃ x, Graph s g x y) ↔ s.mem y W ∧ Positive s y)

variable {s} {N B C F S W E R g : M} {a b c d i j k l x y : M}

theorem At.unique (ha : At s a i k) (h : Models s) (hb : At s a j l) : i = j ∧ k = l := by
  rcases ha with ha|⟨ha,u,hu⟩ <;> rcases hb with hb|⟨hb,v,hv⟩
  · exact h.pair_inj.mp (h.pair_inj.mp (ha.symm.trans hb)).2
  · exact (h.pair_ne_zero _ _ (h.pair_inj.mp (hv.symm.trans ha)).1).elim
  · exact (h.pair_ne_zero _ _ (h.pair_inj.mp (hu.symm.trans hb)).1).elim
  · exact ⟨(h.pair_inj.mp (h.pair_inj.mp (hu.symm.trans hv)).2).1,ha.trans hb.symm⟩

theorem allow_at (h : Models s) (ha : At s a i k) (hb : At s b j l) :
    Allow s a b ↔ i = j ∧ (Succ s k l ∨ Succ s l k) := by
  constructor
  · rintro ⟨r,u,v,hu,hv,he⟩
    obtain ⟨rfl,rfl⟩ := ha.unique h hu
    obtain ⟨rfl,rfl⟩ := hb.unique h hv
    exact ⟨rfl,he⟩
  · rintro ⟨rfl,he⟩
    exact ⟨i,k,l,ha,hb,he⟩

theorem succ_step (h : Models s) (hi : Succ s i k) (hj : Succ s j l) :
    Succ s i j ↔ Succ s k l := by
  constructor
  · intro hv
    have e := succEq h hv hi
    exact e ▸ hj
  · intro hv
    have e := succInj h hv hj
    exact e ▸ hi

theorem up_allow (h : Models s) (hab : UpColour s a b) (hcd : UpColour s c d) :
    Allow s a c ↔ Allow s b d := by
  obtain ⟨i,k,u,ha,hu,rfl⟩ := hab
  obtain ⟨j,l,v,hc,hv,rfl⟩ := hcd
  rw [allow_at h ha hc,allow_at h (show At s (Base s i u) i u from .inl rfl)
    (show At s (Base s j v) j v from .inl rfl)]
  exact and_congr Iff.rfl (or_congr (succ_step h hu hv) (succ_step h hv hu))

theorem upRelation (h : Models s) (C : M) : ∃ R, UpRelation s C R := by
  obtain ⟨X,hX⟩ := TreeRec.pairBox h C C
  obtain ⟨R,hR⟩ : ∃ R, ∀ z, s.mem z R ↔ s.mem z X ∧
    ∃ a b, s.mem a C ∧ s.mem b C ∧ UpColour s a b ∧ z = s.pair a b := by separate_fo h
  refine ⟨R,fun z => (hR z).trans ⟨And.right,fun hz => ⟨?_,hz⟩⟩⟩
  obtain ⟨a,b,ha,hb,_,rfl⟩ := hz
  exact hX a b ha hb

theorem UpRelation.graph (hr : UpRelation s C R) (h : Models s) (a b : M) :
    Graph s R a b ↔ s.mem a C ∧ s.mem b C ∧ UpColour s a b := by
  refine (hr _).trans ⟨?_,fun ⟨ha,hb,he⟩ => ⟨a,b,ha,hb,he,rfl⟩⟩
  rintro ⟨c,d,hc,hd,he,eq⟩
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact ⟨hc,hd,he⟩

theorem UpRelation.compatible (hr : UpRelation s C R) (h : Models s) : Compatible s R :=
  fun a b c d h1 h2 =>
    up_allow h ((hr.graph h a b).mp h1).2.2 ((hr.graph h c d).mp h2).2.2

theorem Built.base (b : Built s N B C F S W E) (ni : Num s i) (nk : Num s k) :
    s.mem (Base s i k) C :=
  (b.palette _).mpr (.inl ⟨i,k,(b.omega _).mpr ni,(b.omega _).mpr nk,rfl⟩)

theorem Built.colorData (b : Built s N B C F S W E) (ha : s.mem a C) :
    ∃ i k, Num s i ∧ Num s k ∧ At s a i k := by
  rcases (b.palette _).mp ha with ⟨i,k,hi,hk,rfl⟩|⟨i,A,z,hi,_,_,_,rfl⟩
  · exact ⟨i,k,(b.omega i).mp hi,(b.omega k).mp hk,.inl rfl⟩
  · exact ⟨i,s.zero,(b.omega i).mp hi,numZero s,.inr ⟨rfl,z,rfl⟩⟩

theorem Built.position (b : Built s N B C F S W E) (hx : s.mem x W) :
    ∃ i k, Num s i ∧ Num s k ∧ Position s x i k := by
  obtain ⟨t,_,_,_,a,p,U,ha,_,_,he⟩ := (b.vertices x).mp hx
  obtain ⟨r,j,hr,hj,hat⟩ := b.colorData ha
  exact ⟨r,j,hr,hj,a,⟨t,p,U,he⟩,hat⟩

theorem UpRelation.allLeft (hr : UpRelation s C R) (h : Models s)
    (b : Built s N B C F S W E) (hx : s.mem x W) : Eligible s C R x := by
  obtain ⟨i,k,ni,nk,a,hc,ha⟩ := b.position hx
  obtain ⟨l,hl⟩ := h.adjoin k k
  have hb := b.base ni (succNum h nk hl)
  exact ⟨a,_,hc,hb,(hr.graph h _ _).mpr
    ⟨hc.in_palette h b.vertices hx,hb,i,k,l,ha,hl,rfl⟩⟩

theorem UpRelation.posRight (hr : UpRelation s C R) (h : Models s)
    (b : Built s N B C F S W E) (hy : s.mem y W) (hp : Positive s y) : Right s C R y := by
  obtain ⟨i,k,⟨a,hc,ha⟩,ne⟩ := hp
  have hcol := hc.in_palette h b.vertices hy
  obtain ⟨j,l,nj,nl,he⟩ := b.colorData hcol
  obtain ⟨rfl,rfl⟩ := ha.unique h he
  rcases splitNum h nl with h0|⟨u,nu,hu⟩
  · exact (ne h0).elim
  have hb := b.base nj nu
  have eq : a = Base s i k := ha.resolve_right fun e => ne e.1
  exact ⟨_,a,hc,hb,(hr.graph h _ _).mpr ⟨hb,hcol,i,u,k,.inl rfl,hu,eq⟩⟩

theorem UpRelation.iso (hr : UpRelation s C R) (h : Models s)
    (b : Built s N B C F S W E) (hg : Mutual s C W E R s.zero g) : UpIso s W E g := by
  have ent : ∀ x y, Graph s g x y → s.mem x W ∧ s.mem y W ∧
      ∃ a d, Col s x a ∧ Col s y d ∧ UpColour s a d := by
    intro x y hxy
    obtain ⟨x',y',eq,hx,hy,a,d,hc,hd,he⟩ := hg.2.1 _ hxy
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact ⟨hx,hy,a,d,hc,hd,((hr.graph h _ _).mp he).2.2⟩
  refine ⟨?_,?_,hg.2.2.1,fun x hx => hg.2.2.2.1 x hx (hr.allLeft h b hx),?_⟩
  · intro z hz
    obtain ⟨u,v,eq,hu,hv,_⟩ := hg.2.1 z hz
    exact ⟨u,v,eq,hu,hv⟩
  · rintro x y i k hxy ⟨a,hc,ha⟩
    obtain ⟨_,_,c,d,hc',hd,j,u,l,hat,hl,rfl⟩ := ent x y hxy
    obtain rfl := hc.unique h hc'
    obtain ⟨rfl,rfl⟩ := ha.unique h hat
    exact ⟨l,hl,_,hd,.inl rfl⟩
  · intro y
    constructor
    · rintro ⟨x,hxy⟩
      obtain ⟨_,hy,_,_,_,hd,i,k,l,_,hl,rfl⟩ := ent x y hxy
      exact ⟨hy,i,l,⟨_,hd,.inl rfl⟩,fun e => h.empty k (e ▸ succMem hl)⟩
    · rintro ⟨hy,hp⟩
      exact hg.2.2.2.2 y hy (hr.posRight h b hy hp)

end ZF.Ray
