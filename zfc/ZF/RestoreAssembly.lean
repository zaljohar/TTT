import ZF.RestoreGeometry
import ZF.RadiusTranslate

/-!
# Pure ZFC reduction of simultaneous assembly to cardinal comparisons

The geometric part is unconditional. The two remaining estimates are
specified by Bounds (only on the full list) and Gaps (matching the
multiplicities of stabilizers for the two positive-gap ranks). No
assumption about coordinate charts or finite realizations occurs in the
antecedent.
-/
namespace ZF.Restore
open Code
variable {M : Type} {s : Str M}

theorem geometry (h : Models s) : Geometry s := by
  intro N L C F J W R g K bl up
  apply geometryFromLaw h bl up _ K
  intro P p U V X Y n sp pr pu pv ru rv nn delta
  exact Ray.translate h bl up sp pr pu pv ru rv nn delta

theorem assembleFromBounds {N L C F J W R g G A S K U H b f : M}
    (h : Models s) (good : TreeRec.Good s H) (can : Canonical s H b) (iso : Ranks.Iso s b f)
    (bl : Ray.Built s N L C F J W R) (up : Ray.UpIso s W R g)
    (ag : Ray.Automorphisms s W R G A) (fam : Tower.Family s G W A S K)
    (prof : Tower.Profiles s N W G A S K) (common : Tower.CommonRanks s N W G A S K U)
    (bd : Bounds s N W K) (gap : Gaps s N W G K) :
    ∃ E, Realizations s b f W E := by
  have c : Context s N W R G A S K U := ⟨h,bl.omega,ag,fam,prof,common,bd,gap⟩
  obtain ⟨V,sh⟩ := geometry h N L C F J W R g K bl up
  obtain ⟨_,net⟩ := c.network bl sh
  exact realize h (canonicalFacts h good can).1 iso net

set_option maxRecDepth 36000
set_option maxHeartbeats 24000000

def geometrySentence : Sentence Geometry := by reify_fo

theorem geometry_closed : (purify geometrySentence.form).Closed := by
  apply purify_closed
  check_fo_closed

theorem pure_geometry : Proves PureZFC (purify geometrySentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro T _ r h v
  exact (geometrySentence.correct r v).mpr (geometry h)

theorem pure_estimates_to_assembly : Proves PureZFC (.imp CardinalEstimates Route.Assembly) := by
  apply (pure_iff (.imp estimatesSentence.form Route.assemblySentence.form)).mpr
  apply complete
  intro T _ r h v e
  exact (Route.assemblySentence.correct r v).mpr
    (assemble h ((estimatesSentence.correct r v).mp e) (geometry h))

theorem pure_estimates_to_tangled : Proves PureZFC (.imp CardinalEstimates TTTModel) :=
  compose pure_estimates_to_assembly Route.pure_assembly_to_tangled

theorem conditional : Proves PureZFC (.imp CardinalEstimates (.imp Route.Transfer NFConsistency)) :=
  compose pure_estimates_to_assembly Route.conditional

end ZF.Restore
