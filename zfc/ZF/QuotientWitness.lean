import ZF.Quotient

/-!
Witness transfer for the full function space in Section 5. A single
choice function on nonempty subsets of X suffices. This theorem does
not require a choice function on all sets in the model, nor does it
assert that arbitrary choices are cylinder functions in Section 6.
-/

namespace ZF.Product
open Stage Ultra TreeRec
variable {M : Type} (s : Str M)

def MapInto (I X f : M) :=
  FunctionOn s I f ∧ ∀ t, s.mem t f → ∃ i x, s.mem i I ∧ s.mem x X ∧ t = s.pair i x

def Space (I X F : M) :=
  ∀ f, s.mem f F ↔ MapInto s I X f

def AnyAt (X R i : M) := ∃ x, s.mem x X ∧ Graph s R i x
def AtValue (R f i : M) := ∃ x, Graph s f i x ∧ Graph s R i x

def Witness (I X K R i x : M) :=
  s.mem i I ∧ s.mem x X ∧
  ∃ A, (∀ y, s.mem y A ↔ s.mem y X ∧ (AnyAt s X R i → Graph s R i y)) ∧ Graph s K A x

def TransferEx (X U F : M) :=
  ∀ R, Large s U (AnyAt s X R) ↔ ∃ f, s.mem f F ∧ Large s U (AtValue s R f)

def FullSpace := ∀ I U X, IsUltra s I U → Inh s X →
  ∃ F Q p, Space s I X F ∧ Atomic s I U F Q p ∧ Inh s Q ∧ TransferEx s X U F

variable {s} {I X F U f i x R K : M}

theorem space (h : Models s) (I X : M) : ∃ F, Space s I X F := by
  obtain ⟨P,hP⟩ := pairBox h I X
  obtain ⟨G,hG⟩ := h.power P
  obtain ⟨F,hF⟩ : ∃ F, ∀ f, s.mem f F ↔ s.mem f G ∧ MapInto s I X f := by separate_fo h
  refine ⟨F,fun f => (hF f).trans ⟨And.right,fun e => ⟨(hG f).mpr ?_,e⟩⟩⟩
  intro t ht
  obtain ⟨a,b,ha,hb,rfl⟩ := e.2 t ht
  exact hP a b ha hb

theorem MapInto.entry (h : Models s) (hf : MapInto s I X f) (e : Graph s f i x) :
    s.mem i I ∧ s.mem x X := by
  obtain ⟨j,y,hj,hy,eq⟩ := hf.2 _ e
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact ⟨hj,hy⟩

def Picks (s : Str M) (X K : M) :=
  ∀ A, Sub s A X → Inh s A → ∃ a, s.mem a A ∧ ∀ z, Graph s K A z ↔ z = a

theorem pick (h : Models s) (X : M) : ∃ K, Picks s X K := by
  obtain ⟨P,hP⟩ := h.power X
  obtain ⟨K,hK⟩ := h.choice P
  exact ⟨K,fun A ha => hK A ((hP A).mpr ha)⟩

theorem witness_at (h : Models s) (hp : Picks s X K) (ne : Inh s X)
    (R : M) (hi : s.mem i I) :
    ∃ x, s.mem x X ∧ (AnyAt s X R i → Graph s R i x) ∧
      ∀ y, Witness s I X K R i y ↔ y = x := by
  obtain ⟨A,hA⟩ : ∃ A, ∀ y, s.mem y A ↔ s.mem y X ∧
      (AnyAt s X R i → Graph s R i y) := by separate_fo h
  have live : Inh s A := by
    by_cases e : AnyAt s X R i
    · obtain ⟨x,hx,rx⟩ := e
      exact ⟨x,(hA x).mpr ⟨hx,fun _ => rx⟩⟩
    · obtain ⟨x,hx⟩ := ne
      exact ⟨x,(hA x).mpr ⟨hx,fun he => (e he).elim⟩⟩
  obtain ⟨x,hx,g⟩ := hp A (fun z hz => ((hA z).mp hz).1) live
  obtain ⟨xm,xr⟩ := (hA x).mp hx
  refine ⟨x,xm,xr,?_⟩
  intro y
  constructor
  · rintro ⟨_,_,B,hB,e⟩
    have eq : B = A := h.ext (fun z => (hB z).trans (hA z).symm)
    exact (g _).mp (eq ▸ e)
  · rintro rfl
    exact ⟨hi,xm,A,hA,(g _).mpr rfl⟩

theorem witnesses (h : Models s) (I R : M) (ne : Inh s X) :
    ∃ f, MapInto s I X f ∧ ∀ i, s.mem i I → (AnyAt s X R i ↔ AtValue s R f i) := by
  obtain ⟨K,hK⟩ := pick h X
  obtain ⟨P,hP⟩ := pairBox h I X
  obtain ⟨f,hf⟩ : ∃ f, ∀ t, s.mem t f ↔ s.mem t P ∧
      ∃ i x, t = s.pair i x ∧ Witness s I X K R i x := by separate_fo h
  have atPair (i x) : Graph s f i x ↔ Witness s I X K R i x := by
    rw [Graph,hf]
    constructor
    · rintro ⟨_,j,y,eq,hy⟩
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
      exact hy
    · exact fun e => ⟨hP _ _ e.1 e.2.1,i,x,rfl,e⟩
  refine ⟨f,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro i hi
    obtain ⟨x,_,_,e⟩ := witness_at h hK ne R hi
    exact ⟨x,(atPair _ _).mpr ((e _).mpr rfl)⟩
  · intro i x y hi hx hy
    obtain ⟨z,_,_,e⟩ := witness_at h hK ne R hi
    exact ((e _).mp ((atPair _ _).mp hx)).trans ((e _).mp ((atPair _ _).mp hy)).symm
  · intro t ht
    obtain ⟨_,i,x,rfl,e⟩ := (hf t).mp ht
    exact ⟨i,x,e.1,e.2.1,rfl⟩
  · intro i hi
    obtain ⟨x,hx,hx',e⟩ := witness_at h hK ne R hi
    constructor
    · exact fun a => ⟨x,(atPair _ _).mpr ((e _).mpr rfl),hx' a⟩
    · rintro ⟨y,fy,ry⟩
      exact ⟨y,((atPair _ _).mp fy).2.1,ry⟩

theorem transfer_ex (h : Models s) (pf : Proper s I U) (ne : Inh s X)
    (sp : Space s I X F) : TransferEx s X U F := by
  intro R
  constructor
  · rintro ⟨A,ha,e⟩
    obtain ⟨g,hg,hg'⟩ := witnesses h I R ne
    exact ⟨g,(sp _).mpr hg,A,ha,fun i hi => (hg' i (pf.2.1 _ ha _ hi)).mp (e i hi)⟩
  · rintro ⟨g,hg,A,ha,e⟩
    refine ⟨A,ha,?_⟩
    intro i hi
    obtain ⟨y,gy,ry⟩ := e i hi
    exact ⟨y,(MapInto.entry h ((sp g).mp hg) gy).2,ry⟩

theorem full_space (h : Models s) : FullSpace s := by
  intro I U X hu ne
  obtain ⟨F,hF⟩ := space h I X
  have family : Family s I F := fun f hf => ((hF f).mp hf).1
  obtain ⟨Q,p,atomic⟩ := atomic_transfer h I U F hu family
  obtain ⟨f,hf,_⟩ := witnesses h I s.zero ne
  obtain ⟨A,fa,_⟩ := atomic.2.2.1 f ((hF _).mpr hf)
  exact ⟨F,Q,p,hF,atomic,⟨A,((atomic.2.1.atPair h _ _).mp fa).1⟩,transfer_ex h hu.1 ne hF⟩

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
def witnessSentence : Sentence FullSpace := by reify_fo
theorem witness_closed : witnessSentence.form.Closed := by check_fo_closed
def WitnessTransfer := purify witnessSentence.form
theorem witness_pure_closed : PureForm WitnessTransfer ∧ WitnessTransfer.Closed :=
  ⟨purify_pure _,purify_closed witness_closed⟩

theorem pure_witness : Proves PureZFC WitnessTransfer := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ r h v
  exact (witnessSentence.correct r v).mpr (full_space h)

end ZF.Product
