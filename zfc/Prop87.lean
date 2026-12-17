import Prop87.Results
import Prop87.Direct

/-! Exact type cardinalities in the two implementations. -/
open Cardinal Ordinal

/-- The direct Lean type and the ordinary set of coded vertices have
the same cardinal at each of the three steps of Proposition 8.7. -/
theorem ZF.TypeCardinal.agreement :
    #Direct.Realization.Palette = ZF.TypeCardinal.palette.card ∧
    (∀ t : ℕ, #{v : Direct.Realization.W // v.time = t} = (ZF.TypeCardinal.slice t).card) ∧
    #(Direct.realRays.W) = ZF.TypeCardinal.carrier.card := by
  obtain ⟨hc,hs,hw⟩ := Direct.Realization.proposition_8_7
  obtain ⟨ec,es,ew⟩ := ZF.TypeCardinal.proposition_8_7
  exact ⟨hc.trans ec.symm,fun t => (hs t).trans (es t).symm,hw.trans ew.symm⟩
