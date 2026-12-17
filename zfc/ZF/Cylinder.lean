import ZF.QuotientFull
import ZF.Tangled
import ZF.RamseyTests

namespace ZF.Cyl
open Stage Ultra Product Code
variable {M : Type} (s : Str M)

/-- A family of tests for local constancy. -/
def Base (G : M) :=
  (∃ J, s.mem J G) ∧
  ∀ J K, s.mem J G → s.mem K G → ∃ L, s.mem L G ∧ TreeRec.Sub s L J ∧ TreeRec.Sub s L K

def Constant (I J f : M) :=
  ∀ i j x, s.mem i I → s.mem j I → Graph s J i j → (Graph s f i x ↔ Graph s f j x)

def Local (I G f : M) := ∃ J, s.mem J G ∧ Constant s I J f

def LocalSpace (I G X F : M) := ∀ f, s.mem f F ↔ MapInto s I X f ∧ Local s I G f

def LocalChoice (I G X F : M) :=
  ∀ R, (∃ J, s.mem J G ∧ ∀ i j x, s.mem i I → s.mem j I → Graph s J i j → s.mem x X →
    (Graph s R i x ↔ Graph s R j x)) →
    ∃ f, s.mem f F ∧ ∀ i, s.mem i I → AnyAt s X R i → AtValue s R f i

def OrderMap (I G A : M) :=
  MapInto s I I A ∧ ∀ J, s.mem J G → ∃ K, s.mem K G ∧
    ∀ i j a b, s.mem i I → s.mem j I → Graph s K i j →
    Graph s A i a → Graph s A j b → Graph s J a b

def LocalSet (I G A : M) := ∃ J, s.mem J G ∧
  ∀ i j, s.mem i I → s.mem j I → Graph s J i j → (s.mem i A ↔ s.mem j A)

def System (N I G U S D T : M) :=
  Base s G ∧ IsUltra s I U ∧ OrderMap s I G S ∧ OrderMap s I G D ∧
  (∀ i j, s.mem i I → Graph s S i j → Graph s D j i) ∧
  (∀ A, LocalSet s I G A →
    (Large s U (fun i => s.mem i A) ↔ Large s U (fun i => ∃ j, Graph s S i j ∧ s.mem j A))) ∧
  FunctionOn s I T ∧
  (∀ i f, s.mem i I → Graph s T i f → Ramsey.Tuple s N N f) ∧
  (∀ i j f g, s.mem i I → Graph s S i j → Graph s T i f → Graph s T j g →
    Ramsey.Follows s N f g) ∧
  (∀ k, s.mem k N → ∃ J, s.mem J G ∧ ∀ i j f g x, s.mem i I → s.mem j I →
    Graph s J i j → Graph s T i f → Graph s T j g → (Graph s f k x ↔ Graph s g k x))

def Streams := ∀ N, Omega s N → ∃ I G U S D T, System s N I G U S D T

/-- Each world has one table of typed links. -/
def Factors (H b I G X V : M) :=
  FunctionOn s I V ∧
  (∀ i E, s.mem i I → Graph s V i E → TypedRequirement s H b X E) ∧
  (∀ k l, (store s b).num k → (store s b).num l → ∃ J, s.mem J G ∧
    ∀ i j E D x y, s.mem i I → s.mem j I → Graph s J i j → Graph s V i E → Graph s V j D →
      s.mem x X → s.mem y X → (Iter.edge s E k l x y ↔ Iter.edge s D k l x y))

def Rel (V k l f g i : M) :=
  ∃ E x y, Graph s V i E ∧ Graph s f i x ∧ Graph s g i y ∧ Iter.edge s E k l x y

def Read (b U V p B : M) :=
  ∀ k l f g a d, (store s b).num k → (store s b).num l → Graph s p f a → Graph s p g d →
    (Iter.edge s B k l a d ↔ Large s U (Rel s V k l f g))

def TransferLaw := ∀ H b I G U X V F Q p B, TreeRec.Good s H → Canonical s H b →
  Base s G → IsUltra s I U → Inh s X → Factors s H b I G X V → LocalSpace s I G X F →
  LocalChoice s I G X F → Atomic s I U F Q p → Read s b U V p B →
  TypedRequirement s H b Q B
end ZF.Cyl
