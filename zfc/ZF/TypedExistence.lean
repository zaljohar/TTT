import ZF.TypedUnique
import ZF.Reduction

/-!
# Witness form of the remaining construction

The internal tree system, syntax table, assignment space and label set are
unique. Two admissible evaluation tables coincide on every entry used by
typed comprehension. Thus a construction may give a single tuple of
witnesses instead of demonstrating invariance under all such choices.
-/
namespace ZF.Code
open TreeRec

variable {M : Type} (s : Str M)

def LinkWitnesses : Prop :=
  ∃ H b u E f a L T, Good s H ∧ Canonical s H b ∧ (∃ x, s.mem x u) ∧
    Iter.Permutation s u f ∧ Iter.ShiftLaw s b u E f ∧ FullAssignments s b u a ∧
    ExactLab s b H L ∧ TypedTruth s b u a E L T ∧ TypedConditions s b u a E L T

set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

def witnessSentence : Sentence LinkWitnesses := by reify_fo
theorem witnessClosed : witnessSentence.form.Closed := by check_fo_closed

def WitnessExistence : Form := purify witnessSentence.form

theorem witness_is_sentence : PureForm WitnessExistence ∧ WitnessExistence.Closed :=
  ⟨purify_pure _,purify_closed witnessClosed⟩

variable {s} {H K b c' u a a' E : M}

theorem good_unique (h : Models s) (hH : Good s H) (hK : Good s K) : H = K :=
  h.ext fun z => ⟨hH.2.2.2 K hK.1 hK.2.1 z,hK.2.2.2 H hH.1 hH.2.1 z⟩

theorem canonical_unique (h : Models s) (hb : Canonical s H b) (hc : Canonical s H c') :
    b = c' := h.ext fun z => (hb z).trans (hc z).symm

theorem FullAssignments.unique (h : Models s)
    (ha : FullAssignments s b u a) (ha' : FullAssignments s b u a') : a = a' :=
  h.ext fun z => (ha z).trans (ha' z).symm

theorem typed_requirement_iff (h : Models s) (good : Good s H)
    (sy : Syntax s (store s b) H) :
    TypedRequirement s H b u E ↔ ∃ a L T,
      FullAssignments s b u a ∧ ExactLab s b H L ∧
      TypedTruth s b u a E L T ∧ TypedConditions s b u a E L T := by
  constructor
  · intro req
    obtain ⟨A,full⟩ := fullAssignments h sy u
    obtain ⟨L,T,hl,ev⟩ := typedTables h good sy full E
    exact ⟨A,L,T,full,hl,ev,req A L T full hl ev⟩
  · rintro ⟨A,L,T,full,hl,ev,th⟩ a L' T' fa hl' ev'
    obtain rfl := FullAssignments.unique h full fa
    exact (typed_invariant h sy full hl ev hl' ev').mp th

theorem links_iff_witnesses (h : Models s) : NeedLinks s ↔ LinkWitnesses s := by
  constructor
  · intro links
    obtain ⟨H,b,good,hb,sy,_⟩ := canonicalCodes h
    obtain ⟨u,E,f,inh,perm,law,req⟩ := links H b good hb
    obtain ⟨a,L,T,rest⟩ := (typed_requirement_iff h good sy).mp req
    exact ⟨H,b,u,E,f,a,L,T,good,hb,inh,perm,law,rest⟩
  · rintro ⟨H,b,u,E,f,a,L,T,good,hb,inh,perm,law,rest⟩ K d hK hd
    obtain rfl := good_unique h good hK
    obtain rfl := canonical_unique h hb hd
    exact ⟨u,E,f,inh,perm,law,(typed_requirement_iff h good (canonicalFacts h good hb).1).mpr
      ⟨a,L,T,rest⟩⟩

theorem pure_links_iff_witnesses :
    Proves PureZFC (SetAx.bic LinkExistence WitnessExistence) := by
  apply (pure_iff (SetAx.bic linksSentence.form witnessSentence.form)).mpr
  apply complete
  intro X _ r h v
  exact (SetAx.evBic _ _).mpr ((linksSentence.correct r v).trans
    ((links_iff_witnesses h).trans (witnessSentence.correct r v).symm))

theorem pure_witnesses_to_consistency :
    Proves PureZFC (.imp WitnessExistence NFConsistency) := by
  apply compose (p := WitnessExistence) (q := LinkExistence) _ pure_links_to_consistency
  apply complete
  intro X _ r h v
  exact ((SetAx.evBic _ _).mp (sound pure_links_iff_witnesses X r h v)).mpr

end ZF.Code
