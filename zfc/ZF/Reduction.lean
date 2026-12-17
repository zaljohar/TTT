import ZF.Construction
import ZF.TypedTable

/-! First-order derivations in pure ZFC. The premise discharged in the bounded construction is isolated
as the existence of a system of typed links with one simultaneous shift.
The syntax, labelling, assignment, iteration, and truth tables are built here.
-/
namespace ZF.Code
open TreeRec
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
variable {M : Type} (s : Str M)

def HasTypedEvaluation : Prop :=
  ∀ H b u E, Good s H → Canonical s H b → ∃ a L T,
    FullAssignments s b u a ∧ ExactLab s b H L ∧
    Shift.Evaluation s (store s b) (tables s u s.zero a s.zero s.zero) (Shift.read s E s.zero L T)

def typedSentence : Sentence HasTypedEvaluation := by reify_fo
theorem typed_closed : typedSentence.form.Closed := by check_fo_closed

def LinkExistence : Form := purify linksSentence.form
theorem links_is_sentence : PureForm LinkExistence ∧ LinkExistence.Closed :=
  ⟨purify_pure _,purify_closed links_closed⟩

variable {s}
theorem arbitraryTypedEvaluation (h : Models s) : HasTypedEvaluation s := by
  intro H b u E hh hc
  have hs := (canonicalFacts h hh hc).1
  obtain ⟨a,full⟩ := fullAssignments h hs u
  obtain ⟨L,T,el,ev⟩ := typedTables h hh hs full E
  exact ⟨a,L,T,full,el,ev⟩

theorem pure_typed_evaluation : Proves PureZFC (purify typedSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ r h v
  exact (typedSentence.correct r v).mpr (arbitraryTypedEvaluation h)

theorem links_to_shift (h : Models s) (hL : NeedLinks s) : Shifted s := by
  obtain ⟨H,b,good,hb,hs,ni,si,_⟩ := canonicalCodes h
  obtain ⟨u,E,f,inh,perm,law,theory⟩ := hL H b good hb
  obtain ⟨F,r,iteration⟩ := Iter.build h hs perm law
  obtain ⟨a,L,T,full,el,ev⟩ := arbitraryTypedEvaluation h H b u E good hb
  have th := theory a L T full el ev
  obtain ⟨t,l,tr⟩ := makeTruth h good hs full inh r
  obtain ⟨pw,lk⟩ := iteration a t l L T
  have va := full_assign (r := r) (t := t) (l := l) h hs full inh
  have vl := full_liftable h hs full ni pw lk
  exact ⟨H,b,u,r,a,t,l,E,F,L,T,hs,va,tr,ni,si,pw,lk,vl,ev,th⟩

theorem pure_links_to_shift :
    Proves PureZFC (.imp LinkExistence (purify shiftSentence.form)) := by
  apply (pure_iff (.imp linksSentence.form shiftSentence.form)).mpr
  apply complete
  intro X _ r h v hyp
  exact (shiftSentence.correct r v).mpr (links_to_shift h ((linksSentence.correct r v).mp hyp))

/-- Modus ponens is admissible in the finite Henkin calculus. -/
theorem detach {T : Form → Prop} {p q : Form}
    (d : Proves T (.imp p q)) (a : Proves T p) : Proves T q := by
  apply complete
  intro X _ r h v
  exact sound d X r h v (sound a X r h v)

theorem compose {T : Form → Prop} {p q r : Form}
    (d : Proves T (.imp p q)) (e : Proves T (.imp q r)) : Proves T (.imp p r) := by
  apply complete
  intro X _ a h v hp
  exact sound e X a h v (sound d X a h v hp)

/-- This is the conditional reduction, in ordinary first-order ZFC. -/
theorem pure_links_to_consistency :
    Proves PureZFC (.imp LinkExistence NFConsistency) :=
  compose (compose pure_links_to_shift pure_erasure) pure_soundness

theorem pure_links_to_no_refutation :
    Proves PureZFC (.imp LinkExistence NoNFRefutation) := by
  apply (pure_iff (.imp linksSentence.form Finite.traceSentence.form)).mpr
  apply complete
  intro X _ r h v hyp
  have hs := links_to_shift h ((linksSentence.correct r v).mp hyp)
  have hc := model_consistency h (eraseInternal h hs)
  exact (Finite.traceSentence.correct r v).mpr ((Finite.trace_iff h).mp hc)

theorem sufficient (build : Proves PureZFC LinkExistence) : Goal :=
  detach pure_links_to_consistency build

/-- The reduction only needs finitely many instances of the axiom schemes. -/
theorem finite_reduction :
    ∃ A : List Form, (∀ q ∈ A, PureZFC q) ∧
      Proves (fun q => q ∈ A) (.imp LinkExistence NFConsistency) :=
  pure_links_to_consistency.finite_support
end ZF.Code
