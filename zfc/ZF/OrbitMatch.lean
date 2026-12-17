import ZF.TowerBridge
import ZF.RecursionBase

/-!
# Equivariant assembly of matched orbits

The pointwise multiplication and inversion laws use the same indices on
the two carriers. There is no faithfulness requirement. Given transversals
with a stabilizer-preserving matching, Separation on a bound for X × Y
constructs one graph which acts by g·r ↦ g·s on every matched orbit.
-/
namespace ZF.Orbit
open Tower Stage

variable {M : Type} (s : Str M)

def Synchronous (G X A Y B : M) : Prop :=
  (∀ g, s.mem g G → Perm s X A g ∧ Perm s Y B g) ∧
  (∀ g, s.mem g G → ∃ j, s.mem j G ∧ Inverse s X A g j ∧ Inverse s Y B g j) ∧
  (∀ g j, s.mem g G → s.mem j G →
    ∃ k, s.mem k G ∧ Product s X A g j k ∧ Product s Y B g j k)

def Reps (G X A R : M) : Prop :=
  Sub s R X ∧
  (∀ x, s.mem x X → ∃ r g, s.mem r R ∧ s.mem g G ∧ act s A g r x) ∧
  (∀ r q g, s.mem r R → s.mem q R → s.mem g G → act s A g r q → r = q)

def SameStab (G A B r q : M) : Prop :=
  ∀ g, s.mem g G → (act s A g r r ↔ act s B g q q)

def Matched (G X A Y B R S p : M) : Prop :=
  Reps s G X A R ∧ Reps s G Y B S ∧ Bij s R S p ∧
  (∀ r q, s.mem r R → s.mem q S → Graph s p r q → SameStab s G A B r q)

def Aligned (G A B R S p x y : M) : Prop :=
  ∃ r q g, s.mem r R ∧ s.mem q S ∧ Graph s p r q ∧ s.mem g G ∧
    act s A g r x ∧ act s B g q y

def Intertwines (G X A Y B f : M) : Prop :=
  ∀ g x z y w, s.mem g G → s.mem x X → s.mem z X → s.mem y Y → s.mem w Y →
    Graph s f x y → Graph s f z w → (act s A g x z ↔ act s B g y w)

def Isomorphism (G X A Y B f : M) : Prop :=
  (∀ p, s.mem p f → ∃ x y, p = s.pair x y ∧ s.mem x X ∧ s.mem y Y) ∧
  Bij s X Y f ∧ Intertwines s G X A Y B f

def Principle : Prop :=
  ∀ G X A Y B R S p, Synchronous s G X A Y B → Matched s G X A Y B R S p →
    ∃ f, Isomorphism s G X A Y B f

variable {s} {G X A Y B R S p f : M}

lemma Synchronous.flip (laws : Synchronous s G X A Y B) : Synchronous s G Y B X A := by
  refine ⟨fun g hg => (laws.1 g hg).symm,?_,?_⟩
  · intro g hg
    obtain ⟨k,hk,a,b⟩ := laws.2.1 g hg
    exact ⟨k,hk,b,a⟩
  · intro g j hg hj
    obtain ⟨k,hk,a,b⟩ := laws.2.2 g j hg hj
    exact ⟨k,hk,b,a⟩

/-- If g·r = j·r', then j⁻¹g sends r to r'. They are the same representative,
    so j⁻¹g fixes r. It fixes the matched representative by equality of
    stabilizers. Applying j gives equality of the two proposed values. -/
lemma translate_unique (laws : Synchronous s G X A Y B) (rx : Reps s G X A R)
    {r r' q q' x y y' g j : M}
    (hr : s.mem r R) (hr' : s.mem r' R) (hq : s.mem q Y)
    (same : SameStab s G A B r q) (uniq : r = r' → q = q')
    (hx : s.mem x X) (hy : s.mem y Y) (hy' : s.mem y' Y)
    (hg : s.mem g G) (hj : s.mem j G)
    (gx : act s A g r x) (jx : act s A j r' x)
    (gy : act s B g q y) (jy : act s B j q' y') :
    y = y' := by
  obtain ⟨i,hi,invX,invY⟩ := laws.2.1 j hj
  obtain ⟨k,hk,mulX,mulY⟩ := laws.2.2 g i hg hi
  have hrX := rx.1 _ hr
  have hrX' := rx.1 _ hr'
  have rr := mulX _ _ _ hrX hx hrX' gx ((invX _ _ hrX' hx).mp jx)
  have eq := rx.2.2 _ _ _ hr hr' hk rr
  have eq' := uniq eq
  subst r' q'
  have fixQ := (same k hk).mp rr
  obtain ⟨w,hw,iw⟩ := (laws.1 i hi).2.1 y hy
  have qw := mulY _ _ _ hq hy hw gy iw
  have eqw := (laws.1 k hk).2.2.2.1 _ _ _ hq hw hq qw fixQ
  subst w
  exact (laws.1 j hj).2.2.2.1 _ _ _ hq hy hy' ((invY _ _ hq hy).mpr iw) jy

lemma aligned_bij (laws : Synchronous s G X A Y B) (matched : Matched s G X A Y B R S p)
    (spec : ∀ x y, s.mem x X → s.mem y Y → (Graph s f x y ↔ Aligned s G A B R S p x y)) :
    Bij s X Y f := by
  obtain ⟨rx,ry,bj,st⟩ := matched
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨r,g,hr,hg,gx⟩ := rx.2.1 _ hx
    obtain ⟨q,hq,rq⟩ := bj.1 _ hr
    obtain ⟨y,hy,gy⟩ := (laws.1 g hg).2.1 _ (ry.1 _ hq)
    exact ⟨y,hy,(spec _ _ hx hy).mpr ⟨r,q,g,hr,hq,rq,hg,gx,gy⟩⟩
  · intro y hy
    obtain ⟨q,g,hq,hg,gy⟩ := ry.2.1 _ hy
    obtain ⟨r,hr,rq⟩ := bj.2.1 _ hq
    obtain ⟨x,hx,gx⟩ := (laws.1 g hg).1.1 _ (rx.1 _ hr)
    exact ⟨x,hx,(spec _ _ hx hy).mpr ⟨r,q,g,hr,hq,rq,hg,gx,gy⟩⟩
  · intro x y w hx hy hw xy xw
    obtain ⟨r,q,g,hr,hq,rq,hg,gx,gy⟩ := (spec _ _ hx hy).mp xy
    obtain ⟨r',q',j,hr',hq',rq',hj,jx,jw⟩ := (spec _ _ hx hw).mp xw
    have unique : r = r' → q = q' := by
      rintro rfl
      exact bj.2.2.1 _ _ _ hr hq hq' rq rq'
    exact translate_unique laws rx hr hr' (ry.1 _ hq) (st _ _ hr hq rq) unique
      hx hy hw hg hj gx jx gy jw
  · intro x z y hx hz hy xy zy
    obtain ⟨r,q,g,hr,hq,rq,hg,gx,gy⟩ := (spec _ _ hx hy).mp xy
    obtain ⟨r',q',j,hr',hq',rq',hj,jz,jy⟩ := (spec _ _ hz hy).mp zy
    have unique : q = q' → r = r' := by
      rintro rfl
      exact bj.2.2.2 _ _ _ hr hr' hq rq rq'
    have same : SameStab s G B A q r := fun k hk => (st _ _ hr hq rq k hk).symm
    exact translate_unique laws.flip ry hq hq' (rx.1 _ hr) same unique
      hy hx hz hg hj gy jy gx jz

lemma aligned_action (laws : Synchronous s G X A Y B) (matched : Matched s G X A Y B R S p)
    (spec : ∀ x y, s.mem x X → s.mem y Y → (Graph s f x y ↔ Aligned s G A B R S p x y))
    (bij : Bij s X Y f) : Intertwines s G X A Y B f := by
  intro j x z y w hj hx hz hy hw xy zw
  obtain ⟨r,q,g,hr,hq,rq,hg,gx,gy⟩ := (spec _ _ hx hy).mp xy
  obtain ⟨k,hk,mulX,mulY⟩ := laws.2.2 g j hg hj
  have doBoth : ∀ a b, s.mem a X → s.mem b Y → act s A j x a → act s B j y b → Graph s f a b := by
    intro a b ha hb ja jb
    exact (spec _ _ ha hb).mpr ⟨r,q,k,hr,hq,rq,hk,
      mulX _ _ _ (matched.1.1 _ hr) hx ha gx ja,
      mulY _ _ _ (matched.2.1.1 _ hq) hy hb gy jb⟩
  constructor
  · intro jz
    obtain ⟨b,hb,jb⟩ := (laws.1 j hj).2.1 _ hy
    exact (bij.2.2.1 _ _ _ hz hb hw (doBoth _ _ hz hb jz jb) zw) ▸ jb
  · intro jw
    obtain ⟨a,ha,ja⟩ := (laws.1 j hj).1.1 _ hx
    exact (bij.2.2.2 _ _ _ ha hz hw (doBoth _ _ ha hw ja jw) zw) ▸ ja

theorem assemble (h : Models s) (laws : Synchronous s G X A Y B)
    (matched : Matched s G X A Y B R S p) :
    ∃ f, Isomorphism s G X A Y B f := by
  obtain ⟨C,hC⟩ := TreeRec.pairBox h X Y
  obtain ⟨f,hf⟩ : ∃ f, ∀ z, s.mem z f ↔ s.mem z C ∧
    ∃ x y, z = s.pair x y ∧ s.mem x X ∧ s.mem y Y ∧ Aligned s G A B R S p x y := by
    separate_fo h
  have spec : ∀ x y, s.mem x X → s.mem y Y → (Graph s f x y ↔ Aligned s G A B R S p x y) := by
    intro x y hx hy
    refine (hf _).trans ⟨?_,fun a => ⟨hC _ _ hx hy,x,y,rfl,hx,hy,a⟩⟩
    rintro ⟨_,u,v,e,_,_,a⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact a
  have bij := aligned_bij laws matched spec
  refine ⟨f,?_,bij,aligned_action laws matched spec bij⟩
  intro z hz
  obtain ⟨_,x,y,eq,hx,hy,_⟩ := (hf _).mp hz
  exact ⟨x,y,eq,hx,hy⟩

def sentence : Sentence Principle := by reify_fo
theorem closed : (purify sentence.form).Closed := by
  apply purify_closed
  check_fo_closed

theorem pure_orbit_matching : Proves PureZFC (purify sentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro U _ r h v
  exact (sentence.correct r v).mpr (fun _ _ _ _ _ _ _ _ => assemble h)

end ZF.Orbit
