import ZF.BethProof

/-!
# Pure first-order ZFC proves NF consistency, with the hereditary bound

Importing this module suffices for both routes. The first route discharges
the exact Assembly and Transfer sentences. The second proves the bounded
existence theorem first and uses internal soundness. Neither route needs a
model of the ambient theory or the earlier external consistency result.
-/
namespace ZF.Beth
open Code
set_option maxRecDepth 60000
set_option maxHeartbeats 65000000

def constructionSentence : Sentence WithinFour := by reify_fo
def Construction := purify constructionSentence.form

theorem construction_closed : constructionSentence.form.Closed := by check_fo_closed

theorem construction_is_sentence : PureForm Construction ∧ Construction.Closed :=
  ⟨purify_pure _,purify_closed construction_closed⟩

theorem pure_construction : Proves PureZFC Construction := by
  apply (pure_iff constructionSentence.form).mpr
  apply complete
  intro M _ s h v
  exact (constructionSentence.correct s v).mpr (within_four h)

theorem pure_extract : Proves PureZFC (.imp Construction BoundedExistence) := by
  apply (pure_iff (.imp constructionSentence.form hereditarySentence.form)).mpr
  apply complete
  intro M _ s h v hyp
  exact (hereditarySentence.correct s v).mpr (((constructionSentence.correct s v).mp hyp).model h)

theorem pure_bounded_model : Proves PureZFC BoundedExistence :=
  detach pure_extract pure_construction

theorem pure_nf_model : Proves PureZFC (purify internalSentence.form) :=
  detach pure_bounded_internal pure_bounded_model

theorem zfc_con_nf : Proves PureZFC NFConsistency :=
  detach pure_bounded_consistency pure_bounded_model

theorem zfc_no_nf_refutation : Proves PureZFC NoNFRefutation :=
  detach pure_bounded_notrace pure_bounded_model

theorem finite_zfc_con_nf : ∃ A : List Form, (∀ q ∈ A, PureZFC q) ∧
    Proves (fun q => q ∈ A) NFConsistency := zfc_con_nf.finite_support

end ZF.Beth

namespace ZF

/-- End-to-end proof through the bounded construction and internal soundness. -/
theorem zfc_proves_con_nf : Proves PureZFC Code.NFConsistency := Beth.zfc_con_nf

theorem end_to_end : Proves PureZFC Code.Route.Assembly ∧
    Proves PureZFC Code.Route.Transfer ∧ Proves PureZFC Beth.Construction ∧
    Proves PureZFC Beth.BoundedExistence ∧ Proves PureZFC Code.NFConsistency ∧
    Proves PureZFC Code.NoNFRefutation ∧ Proves PureZFC Code.Finite.AllBounds :=
  ⟨Code.Route.pure_assembly,Code.Route.pure_transfer,Beth.pure_construction,
   Beth.pure_bounded_model,zfc_proves_con_nf,Beth.zfc_no_nf_refutation,Code.Route.zfc_all_bounds⟩

end ZF
