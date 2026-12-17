import ZF.EstimateInduction
import ZF.EstimateGaps
import ZF.CountUpper
import ZF.RestoreAssembly
import ZF.Transfer

/-! The profile induction and the gap comparison discharge both
cardinality obligations. No instance of the external Direct construction
is used. -/
namespace ZF.Estimate
variable {M : Type} {s : Str M} {N L C D J W E G A S K : M}

theorem both (h : Models s) (b : Ray.Built s N L C D J W E)
    (ag : Ray.Automorphisms s W E G A) (fam : Tower.Family s G W A S K) :
    Restore.Bounds s N W K ∧ Restore.Gaps s N W G K := by
  have step : StepBound s G W A S := by
    intro X f H n j Y B Z B' U O O' Q R V t sf a nn sj vx vy hu cl cl' pk pp pw em vi ec
    exact Orbit.step_upper h b ag fam.1 t sf a nn sj vx vy hu cl cl' pk pp pw em vi ec
  exact ⟨bounds h b ag fam step,gaps h b ag fam (upper h b ag fam step)⟩

theorem estimates (h : Models s) : Restore.Estimates s := by
  intro N L C F J W R g G A S K bl _ _ _ _ ag _ fam _ _ _ _ _
  exact both h bl ag fam

theorem pure_estimates : Proves PureZFC Restore.CardinalEstimates := by
  apply (pure_iff Restore.estimatesSentence.form).mpr
  apply complete
  intro T _ r h v
  exact (Restore.estimatesSentence.correct r v).mpr (estimates h)

end ZF.Estimate

namespace ZF.Code.Route

theorem pure_assembly : Proves PureZFC Assembly :=
  detach Restore.pure_estimates_to_assembly Estimate.pure_estimates

theorem pure_finite_realization : Proves PureZFC FiniteRealization :=
  detach pure_assembly_to_chains pure_assembly

theorem pure_tangled : Proves PureZFC TTTModel :=
  detach pure_assembly_to_tangled pure_assembly

theorem pure_witnesses : Proves PureZFC WitnessExistence :=
  detach pure_transfer pure_tangled

/-- Discharge the two exact sentences occurring in Route.conditional. -/
theorem zfc_con_nf : Proves PureZFC NFConsistency := finish pure_assembly

theorem zfc_no_nf_refutation : Proves PureZFC NoNFRefutation :=
  detach pure_assembly_no_trace pure_assembly

theorem zfc_all_bounds : Proves PureZFC Finite.AllBounds :=
  detach pure_assembly_bounds pure_assembly

theorem finite_zfc_con_nf : ∃ A : List Form, (∀ q ∈ A, PureZFC q) ∧
    Proves (fun q => q ∈ A) NFConsistency := zfc_con_nf.finite_support

end ZF.Code.Route
