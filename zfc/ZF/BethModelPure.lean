import ZF.BethModel
import ZF.BethLimit

/-! A hereditary bound on all the witnesses of the internal soundness
argument, with both consistency formulations as consequences. -/
namespace ZF.Beth
open TreeRec Code
variable {M : Type} (s : Str M)

def SmallLinks :=
  ∃ N B C D L H b u E f, Four s N B C D L ∧ s.mem H L ∧ s.mem u L ∧
    Good s H ∧ Canonical s H b ∧ Ultra.Inh s u ∧ Iter.Permutation s u f ∧
    Iter.ShiftLaw s b u E f ∧ TypedRequirement s H b u E

def HereditaryModel (D H b u : M) :=
  ∃ r a t l, Hereditary s D (modelTuple s H b u r a t l) ∧
    Syntax s (store s b) H ∧ Assignments s (store s b) (tables s u r a t l) ∧
    Truth s (store s b) (tables s u r a t l) ∧
    NFconditions (store s b) (tables s u r a t l)

def HasHereditaryModel :=
  ∃ N B C D L H b u, Four s N B C D L ∧ HereditaryModel s D H b u

variable {s} {N B C D L H b u : M}

theorem BoundedModel.hereditary (hm : BoundedModel s L H b u)
    (h : Models s) (four : Four s N B C D L) : HereditaryModel s D H b u := by
  obtain ⟨r,a,t,l,sm,model⟩ := hm
  exact ⟨r,a,t,l,four.hered h sm,model⟩

theorem HereditaryModel.internal (hm : HereditaryModel s D H b u) : InternalModel s := by
  obtain ⟨r,a,t,l,_,model⟩ := hm
  exact ⟨H,b,u,r,a,t,l,model⟩

theorem HasHereditaryModel.internal (hm : HasHereditaryModel s) : InternalModel s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,model⟩ := hm
  exact model.internal

theorem SmallLinks.erasure (sl : SmallLinks s) (h : Models s) : HasHereditaryModel s := by
  obtain ⟨N,B,C,D,L,H,b,u,E,f,four,hs,us,good,hb,inh,perm,law,req⟩ := sl
  have cl := (four.closures h).2.2.2
  have sm := smallModel h cl hs us good hb inh perm law req
  exact ⟨N,B,C,D,L,H,b,u,four,sm.hereditary h four⟩

set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
def smallLinksSentence : Sentence SmallLinks := by reify_fo
def hereditarySentence : Sentence HasHereditaryModel := by reify_fo
def SmallLinkExistence := purify smallLinksSentence.form
def BoundedExistence := purify hereditarySentence.form

theorem smallLinksClosed : smallLinksSentence.form.Closed := by check_fo_closed
theorem hereditaryClosed : hereditarySentence.form.Closed := by check_fo_closed
theorem bounded_is_sentence : PureForm BoundedExistence ∧ BoundedExistence.Closed :=
  ⟨purify_pure _,purify_closed hereditaryClosed⟩

theorem pure_bounded_erasure : Proves PureZFC (.imp SmallLinkExistence BoundedExistence) := by
  apply (pure_iff (.imp smallLinksSentence.form hereditarySentence.form)).mpr
  apply complete
  intro X _ r h v hyp
  exact (hereditarySentence.correct r v).mpr (((smallLinksSentence.correct r v).mp hyp).erasure h)

theorem pure_bounded_internal :
    Proves PureZFC (.imp BoundedExistence (purify internalSentence.form)) := by
  apply (pure_iff (.imp hereditarySentence.form internalSentence.form)).mpr
  apply complete
  intro X _ r h v hyp
  exact (internalSentence.correct r v).mpr (((hereditarySentence.correct r v).mp hyp).internal)

theorem pure_bounded_consistency : Proves PureZFC (.imp BoundedExistence NFConsistency) :=
  compose pure_bounded_internal pure_soundness

theorem pure_bounded_notrace : Proves PureZFC (.imp BoundedExistence NoNFRefutation) := by
  apply (pure_iff (.imp hereditarySentence.form Finite.traceSentence.form)).mpr
  apply complete
  intro X _ r h v hyp
  exact (Finite.traceSentence.correct r v).mpr ((Finite.trace_iff h).mp
    (model_consistency h ((hereditarySentence.correct r v).mp hyp).internal))

theorem pure_small_consistency : Proves PureZFC (.imp SmallLinkExistence NFConsistency) :=
  compose pure_bounded_erasure pure_bounded_consistency

theorem pure_small_notrace : Proves PureZFC (.imp SmallLinkExistence NoNFRefutation) :=
  compose pure_bounded_erasure pure_bounded_notrace

end ZF.Beth
