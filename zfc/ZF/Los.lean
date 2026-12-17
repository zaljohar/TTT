import ZF.LosComp

/-! Transfer for the local ultraproduct, including the typed comprehension
scheme indexed by the ambient model's own syntax. -/
namespace ZF.Cyl
open Code
variable {M : Type} {s : Str M}

theorem transferLaw (h : Models s) : TransferLaw s := by
  intro H b I G U X V F Q p B good hb base ultra ne factors space choice atom read C L T aq lab ev
  have sy := (canonicalFacts h good hb).1
  obtain ⟨A,af⟩ := fullAssignments h sy F
  obtain ⟨a,au⟩ := fullAssignments h sy X
  have r : Los.Frame s H b I G U X V F Q p B A a C L T :=
    ⟨h,good,sy,base,ultra,ne,factors,space,choice,atom,read,af,au,aq,lab,ev⟩
  exact r.typed

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def transferSentence : Sentence TransferLaw := by reify_fo
theorem transferClosed : transferSentence.form.Closed := by check_fo_closed
theorem pure_transfer : Proves PureZFC (purify transferSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro N _ r hr val
  exact (transferSentence.correct r val).mpr (transferLaw hr)
end ZF.Cyl
