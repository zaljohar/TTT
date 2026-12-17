import ZF.Generate
import ZF.Truth
import ZF.Iterate
import ZF.Shift
import ZF.TypedLabels
import ZF.Least
import ZF.TheoryPure

/-! The construction and the exact pure-language goal. The formula of
the goal itself does not mention TTT, models, or the external proof. -/
namespace ZF.Code
open TreeRec

def NFConsistency : Form := purify conSentence.form
def NoNFRefutation : Form := purify Finite.traceSentence.form

theorem consistency_is_sentence : PureForm NFConsistency ∧ NFConsistency.Closed :=
  ⟨purify_pure _,purify_closed con_closed⟩
theorem no_refutation_is_sentence : PureForm NoNFRefutation ∧ NoNFRefutation.Closed :=
  ⟨purify_pure _,purify_closed Finite.trace_closed⟩

/-- This is a definition of the goal, not a proof of it. -/
def Goal : Prop := Proves PureZFC NFConsistency

theorem goal_iff_no_refutation : Goal ↔ Proves PureZFC NoNFRefutation := by
  unfold Goal NFConsistency NoNFRefutation
  rw [pure_iff,pure_iff]
  constructor
  · intro g
    apply complete
    intro M _ s h v
    exact (Finite.traceSentence.correct s v).mpr
      ((Finite.trace_iff h).mp ((conSentence.correct s v).mp (sound g M s h v)))
  · intro g
    apply complete
    intro M _ s h v
    exact (conSentence.correct s v).mpr
      ((Finite.trace_iff h).mpr ((Finite.traceSentence.correct s v).mp (sound g M s h v)))

theorem pure_least : Proves PureZFC (purify Finite.leastSentence.form) :=
  (pure_iff _).mpr Finite.ZFC_has_least
theorem pure_trace_equivalence :
    Proves PureZFC (SetAx.bic NFConsistency NoNFRefutation) :=
  (pure_iff _).mpr Finite.ZFC_trace_iff
theorem pure_soundness :
    Proves PureZFC (.imp (purify internalSentence.form) NFConsistency) :=
  (pure_iff _).mpr zfc_soundness
theorem pure_erasure :
    Proves PureZFC (.imp (purify shiftSentence.form) (purify internalSentence.form)) :=
  (pure_iff _).mpr shift_to_model

variable {M : Type} (s : Str M)
def Canonical (H b : M) : Prop :=
  ∀ z, s.mem z b ↔ s.mem z H ∧ Fact s (Gen.raw s) z

def HasCodes : Prop :=
  ∃ H b, Good s H ∧ Canonical s H b ∧ Syntax s (store s b) H ∧
    Shift.NumInd s (store s b) ∧ Shift.StratInd s (store s b) ∧
    FmInd s (store s b) ∧ CtxInd s (store s b)

def HasTruth : Prop :=
  ∀ H b u r, Good s H → Canonical s H b → (∃ x, s.mem x u) →
    ∃ a t l, FullAssignments s b u a ∧ Assignments s (store s b) (tables s u r a t l) ∧
      Truth s (store s b) (tables s u r a t l)

/-- Given arbitrary input links, use the least labelling relation and
the compositional truth clauses. Only adjacent comprehension is needed
once one common shift has been obtained. -/
def TypedRequirement (H b u E : M) : Prop :=
  ∀ a L T, FullAssignments s b u a → ExactLab s b H L →
    Shift.Evaluation s (store s b) (tables s u s.zero a s.zero s.zero)
      (Shift.read s E s.zero L T) →
    Shift.TypedTheory s (store s b) (tables s u s.zero a s.zero s.zero)
      (Shift.read s E s.zero L T)

def NeedLinks : Prop :=
  ∀ H b, Good s H → Canonical s H b →
    ∃ u E f, (∃ x, s.mem x u) ∧ Iter.Permutation s u f ∧ Iter.ShiftLaw s b u E f ∧
      TypedRequirement s H b u E

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def codesSentence : Sentence HasCodes := by reify_fo
def truthSentence : Sentence HasTruth := by reify_fo
def linksSentence : Sentence NeedLinks := by reify_fo
theorem codes_closed : codesSentence.form.Closed := by check_fo_closed
theorem truth_closed : truthSentence.form.Closed := by check_fo_closed
theorem links_closed : linksSentence.form.Closed := by check_fo_closed

variable {s} {H b : M}
theorem canonicalFacts (h : Models s) (hh : Good s H) (hb : Canonical s H b) :
    Syntax s (store s b) H ∧ Shift.NumInd s (store s b) ∧ Shift.StratInd s (store s b) ∧
      FmInd s (store s b) ∧ CtxInd s (store s b) := by
  have tree : Trees s H := ⟨hh.1,hh.2.1⟩
  rw [pack (ModelsFree h) tree.1 tree.2 (Gen.bounded tree) hb]
  exact ⟨Gen.syntax_raw h tree,Gen.numInd h tree,Gen.stratInd h tree,
    Gen.fmInd h tree,Gen.ctxInd h tree⟩

theorem canonicalCodes (h : Models s) : HasCodes s := by
  obtain ⟨K,hK⟩ := existsGood h
  obtain ⟨B,hB⟩ : ∃ B, ∀ x, s.mem x B ↔ s.mem x K ∧ Fact s (Gen.raw s) x := by
    separate_fo h
  exact ⟨K,B,hK,hB,canonicalFacts h hK hB⟩

theorem allTruth (h : Models s) : HasTruth s := by
  intro K B u r hh hb inh
  have sy := (canonicalFacts h hh hb).1
  obtain ⟨A,full⟩ := fullAssignments h sy u
  obtain ⟨T,L,tr⟩ := makeTruth h hh sy full inh r
  exact ⟨A,T,L,full,full_assign h sy full inh,tr⟩

theorem pure_codes : Proves PureZFC (purify codesSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro N _ r h v
  exact (codesSentence.correct r v).mpr (canonicalCodes h)

theorem pure_truth : Proves PureZFC (purify truthSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro N _ r h v
  exact (truthSentence.correct r v).mpr (allTruth h)

end ZF.Code
