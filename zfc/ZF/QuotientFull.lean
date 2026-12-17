import ZF.QuotientExt

/-! Uniform consequence for arbitrary common-carrier families and all
    internally indexed binary predicates in Section 5.2. -/
namespace ZF.Product
open Ultra

def FullTransfer {M : Type} (s : Str M) :=
  ∀ I U X, IsUltra s I U → Inh s X →
    ∃ F Q p, Space s I X F ∧ Atomic s I U F Q p ∧ Inh s Q ∧ TransferEx s X U F ∧
      ∀ R, ∃ E, Reads s I U Q p R E ∧ (Large s U (ExtAt s X R) → ExtOn s Q E)

theorem full_transfer {M : Type} {s : Str M} (h : Models s) : FullTransfer s := by
  intro I U X hu ne
  obtain ⟨F,Q,p,sp,atom,live,tr⟩ := full_space h I U X hu ne
  refine ⟨F,Q,p,sp,atom,live,tr,?_⟩
  intro R
  obtain ⟨E,reads⟩ := atom.2.2.2.2.2.1 R
  have into : ∀ f, s.mem f F → MapInto s I X f := fun f => (sp f).mp
  have family : Family s I F := fun f hf => (into f hf).1
  exact ⟨E,reads,ext_transfer h I U X F Q p R E hu family into atom tr reads⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
def fullSentence : Sentence FullTransfer := by reify_fo
theorem full_closed : fullSentence.form.Closed := by check_fo_closed
def FullQuotient := purify fullSentence.form
theorem full_pure_closed : PureForm FullQuotient ∧ FullQuotient.Closed :=
  ⟨purify_pure _,purify_closed full_closed⟩

theorem pure_full : Proves PureZFC FullQuotient := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ r h v
  exact (fullSentence.correct r v).mpr (full_transfer h)
end ZF.Product
