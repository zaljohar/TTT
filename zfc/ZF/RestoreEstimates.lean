import ZF.RestoreInterval

/-! The remaining cardinal requirements have no dependency on syntax,
truth, finite selections, or coordinate charts. -/
namespace ZF.Restore
open Ray Code
variable {M : Type} (s : Str M)

def Estimates :=
  ∀ N L C F J W R g G A S K,
    Built s N L C F J W R → Homogeneous s C F W R → ColourAutos s C F W R →
    FullClasses s N C W → UpIso s W R g → Automorphisms s W R G A →
    Tower.Permutations s G W A → Tower.Family s G W A S K →
    Tower.Profiles s N W G A S K → Incidence s C W R → FinExtend s W R G →
    Rigid s W G → NoPairs s N W G A S →
    Bounds s N W K ∧ Gaps s N W G K

def Geometry :=
  ∀ N L C F J W R g K, Built s N L C F J W R →
    UpIso s W R g → ∃ V, Shifts s N W R K V

variable {s}

theorem assemble (h : Models s) (est : Estimates s) (geo : Geometry s) : Route.Assemble s := by
  intro H b f good can iso N L C F J W R g G A S K U
    bl ho ca fc up ag perm fam prof inc ext rig np common
  obtain ⟨bd,gap⟩ := est N L C F J W R g G A S K bl ho ca fc up ag perm fam prof inc ext rig np
  have c : Context s N W R G A S K U := ⟨h,bl.omega,ag,fam,prof,common,bd,gap⟩
  obtain ⟨V,sh⟩ := geo N L C F J W R g K bl up
  obtain ⟨_,net⟩ := c.network bl sh
  exact realize h (canonicalFacts h good can).1 iso net

set_option maxRecDepth 36000
set_option maxHeartbeats 22000000

def estimatesSentence : Sentence Estimates := by reify_fo
def CardinalEstimates := purify estimatesSentence.form
theorem estimates_sentence : PureForm CardinalEstimates ∧ CardinalEstimates.Closed := by
  refine ⟨purify_pure _,purify_closed ?_⟩
  check_fo_closed

end ZF.Restore
