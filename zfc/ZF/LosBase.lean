import ZF.LosVal
import ZF.Cylinder

/-! Uniform support and transfer are internal predicates on annotations.
The frame groups the hypotheses for their proofs; it is never a parameter
to internal Separation. -/
namespace ZF.Code.Los
open Stage Product Support Ultra Cyl
variable {M : Type} (s : Str M)

def World (b X a V L z E t : M) :=
  Graph s V z E ∧ TypedTruth s b X a E L t

def Event (b X a V L m v q z : M) :=
  ∃ E t w, World s b X a V L z E t ∧ s.mem w a ∧ View s b z v w ∧ Sat s t m w q

def StableAt (b I G X V a L m v q J : M) :=
  s.mem J G ∧ ∀ z z' E E' t t' w w',
    s.mem z I → s.mem z' I → Graph s J z z' →
    World s b X a V L z E t → World s b X a V L z' E' t' →
    s.mem w a → s.mem w' a → NearAt s b v z z' w w' →
    (Sat s t m w q ↔ Sat s t' m w' q)

def Uniform (b I G X V A a L m q : M) :=
  ∀ v, s.mem v A → ∃ J, StableAt s b I G X V a L m v q J

def Transfer (b U X V P A a C L T m q : M) :=
  ∀ v d, s.mem v A → s.mem d C → Projects s b P v d →
    (Sat s T m d q ↔ Large s U (Event s b X a V L m v q))

structure Frame (H b I G U X V F Q P B A a C L T : M) : Prop where
  mod : Models s
  good : TreeRec.Good s H
  sy : Syntax s (store s b) H
  base : Base s G
  ultra : IsUltra s I U
  ne : Inh s X
  factors : Factors s H b I G X V
  space : LocalSpace s I G X F
  choice : LocalChoice s I G X F
  atom : Atomic s I U F Q P
  read : Read s b U V P B
  af : FullAssignments s b F A
  au : FullAssignments s b X a
  aq : FullAssignments s b Q C
  lab : ExactLab s b H L
  ev : TypedTruth s b Q C B L T

variable {s} {H b I G U X V F Q P B A a C L T z E t m p q v w f R J : M}
namespace Frame
variable (r : Frame s H b I G U X V F Q P B A a C L T)
include r

theorem maps (f : M) (hf : s.mem f F) : MapInto s I X f :=
  ((r.space _).mp hf).1

theorem family : Family s I F := fun _ hf => (r.maps _ hf).1

theorem world (hz : s.mem z I) : ∃ E t, World s b X a V L z E t := by
  obtain ⟨E,hE⟩ := r.factors.1.1 _ hz
  obtain ⟨L',t,hl,ev⟩ := typedTables r.mod r.good r.sy r.au E
  obtain rfl := ExactLab.unique r.mod r.lab hl
  exact ⟨E,t,hE,ev⟩

theorem theory (hz : s.mem z I) (wt : World s b X a V L z E t) :
    TypedConditions s b X a E L t :=
  r.factors.2.1 _ _ hz wt.1 _ _ _ r.au r.lab wt.2

theorem view (hv : s.mem v A) (hz : s.mem z I) : ∃ w, s.mem w a ∧ View s b z v w :=
  view_exists r.mod r.sy r.af r.au r.maps hv hz

theorem view_unique {w' : M} (hv : s.mem v A) (hz : s.mem z I)
    (hw : s.mem w a) (hw' : s.mem w' a) (vw : View s b z v w) (vw' : View s b z v w') :
    w = w' := by
  have val := (r.af _).mp hv
  have eq (i x y) (ni : (store s b).num i) (hx : Get s w i x) (hy : Get s w' i y) :
      x = y := by
    obtain ⟨g,hg⟩ := val.2.1 i ni
    exact (r.family _ (val.typed r.mod hg).2).2 _ _ _ hz
      (vw _ _ _ ni hg hx) (vw' _ _ _ ni hg hy)
  have left := (r.au _).mp hw
  have right := (r.au _).mp hw'
  apply r.mod.ext
  intro p
  constructor
  · intro hp
    obtain ⟨i,x,ni,_,rfl⟩ := left.1 _ hp
    obtain ⟨y,hy⟩ := right.2.1 _ ni
    obtain rfl := eq i x y ni hp hy
    exact hy
  · intro hp
    obtain ⟨i,y,ni,_,rfl⟩ := right.1 _ hp
    obtain ⟨x,hx⟩ := left.2.1 _ ni
    obtain rfl := eq i x y ni hx hp
    exact hx

theorem event (lab : Annot.lab s L m p q) (hv : s.mem v A) (hz : s.mem z I)
    (wt : World s b X a V L z E t) (hw : s.mem w a) (vw : View s b z v w) :
    Event s b X a V L m v q z ↔ Sat s t m w q := by
  refine ⟨?_,fun e => ⟨E,t,w,wt,hw,vw,e⟩⟩
  rintro ⟨D,t',w',wt',hw',vw',e⟩
  obtain rfl := r.factors.1.2 _ _ _ hz wt.1 wt'.1
  obtain rfl := r.view_unique hv hz hw hw' vw vw'
  exact (typed_unique r.mod r.sy r.au r.lab wt'.2 wt.2 _ _ _ lab _ hw).mp e

theorem pickRep {d : M} (hd : s.mem d Q) : ∃ g, s.mem g F ∧ Graph s P g d := by
  obtain ⟨g,hg⟩ := r.atom.2.2.2.1 _ hd
  exact ⟨g,((r.atom.2.1.atPair r.mod _ _).mp hg).2.1,hg⟩

theorem project (hf : s.mem f F) : ∃ d, s.mem d Q ∧ Graph s P f d := by
  obtain ⟨d,hd,_⟩ := r.atom.2.2.1 _ hf
  exact ⟨d,((r.atom.2.1.atPair r.mod _ _).mp hd).1,hd⟩

theorem point {i : M} (ni : (store s b).num i) (hv : s.mem v A) :
    ∃ J, s.mem J G ∧ ∀ z z' w w' x y,
      s.mem z I → s.mem z' I → Graph s J z z' → NearAt s b v z z' w w' →
      Get s w i x → Get s w' i y → x = y := by
  have val := (r.af _).mp hv
  obtain ⟨g,hg⟩ := val.2.1 _ ni
  obtain ⟨mg,J,hJ,const⟩ := (r.space _).mp (val.typed r.mod hg).2
  refine ⟨J,hJ,?_⟩
  intro z z' w w' x y hz hz' hj near hx hy
  rcases near i x y ni hx hy with eq|⟨g',hg',gx,gy⟩
  · exact eq
  · obtain rfl := val.2.2 _ _ _ ni hg hg'
    exact mg.1.2 _ _ _ hz' ((const _ _ _ hz hz' hj).mp gx) gy

theorem pickLocal (P' : M → M → Prop)
    (defP : ∀ D, ∃ R, ∀ t, s.mem t R ↔ s.mem t D ∧ ∃ z x, t = s.pair z x ∧ P' z x)
    (hj : s.mem J G)
    (loc : ∀ i j x, s.mem i I → s.mem j I → Graph s J i j → s.mem x X →
      (P' i x ↔ P' j x)) :
    ∃ f, s.mem f F ∧ ∀ i x, s.mem i I → Graph s f i x →
      (∃ y, s.mem y X ∧ P' i y) → P' i x := by
  obtain ⟨D,hD⟩ := TreeRec.pairBox r.mod I X
  obtain ⟨R,hr⟩ := defP D
  have e {i x} (hi : s.mem i I) (hx : s.mem x X) : Graph s R i x ↔ P' i x := by
    refine (hr _).trans ⟨?_,fun a => ⟨hD i x hi hx,i,x,rfl,a⟩⟩
    rintro ⟨_,j,y,b,a⟩
    obtain ⟨rfl,rfl⟩ := r.mod.pair_inj.mp b
    exact a
  obtain ⟨f,hf,g⟩ := r.choice R ⟨J,hj,fun i j x hi hj' ij hx =>
    (e hi hx).trans ((loc i j x hi hj' ij hx).trans (e hj' hx).symm)⟩
  refine ⟨f,hf,?_⟩
  rintro i x hi fx ⟨y,hy,py⟩
  obtain ⟨t,ft,pt⟩ := g i hi ⟨y,hy,(e hi hy).mpr py⟩
  obtain rfl := (r.family _ hf).2 _ _ _ hi fx ft
  exact (e hi (MapInto.entry r.mod (r.maps _ hf) fx).2).mp pt

end Frame

theorem large_congr {D R : M → Prop} (hu : IsUltra s I U)
    (e : ∀ z, s.mem z I → (D z ↔ R z)) : Large s U D ↔ Large s U R :=
  ⟨fun ⟨A,ha,p⟩ => ⟨A,ha,fun z hz => (e z (hu.1.2.1 _ ha _ hz)).mp (p z hz)⟩,
   fun ⟨A,ha,p⟩ => ⟨A,ha,fun z hz => (e z (hu.1.2.1 _ ha _ hz)).mpr (p z hz)⟩⟩

theorem large_imp {D R : M → Prop} (hu : IsUltra s I U)
    (dd : ∃ A, ∀ i, s.mem i A ↔ s.mem i I ∧ D i) :
    Large s U (fun i => D i → R i) ↔ (Large s U D → Large s U R) := by
  constructor
  · exact fun a b => Large.combine hu.1 a b (fun _ _ f x => f x)
  · intro t
    by_cases hd : Large s U D
    · obtain ⟨A,ha,g⟩ := t hd
      exact ⟨A,ha,fun i hi _ => g i hi⟩
    · obtain ⟨A,ha,g⟩ := large_not hu dd hd
      exact ⟨A,ha,fun i hi x => (g i hi x).elim⟩
end ZF.Code.Los
