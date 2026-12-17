import ZF.Streams
import ZF.Los
import ZF.CylShift
import ZF.Route

/-!
# Discharge the Transfer obligation inside the original first-order calculus

We use increasing futures and a reversed past. Decisions about local
events are invariant under advancing the cut. There is no appeal to a
shift-invariant ultrafilter on all events, or to external standardness
of the natural numbers of a ZFC model.
-/
namespace ZF.Code.Route

theorem transfer {M : Type} {s : Str M} (h : Models s) (tt : Tangled s) :
    LinkWitnesses s :=
  Cyl.typed_shift h (Cyl.streams h) (Cyl.transferLaw h) tt

theorem pure_transfer : Proves PureZFC Transfer := by
  apply (pure_iff (.imp tangledSentence.form witnessSentence.form)).mpr
  apply complete
  intro M _ r h v ht
  exact (witnessSentence.correct r v).mpr (transfer h ((tangledSentence.correct r v).mp ht))

theorem pure_tangled_consistency : Proves PureZFC (.imp TTTModel NFConsistency) :=
  compose pure_transfer pure_witnesses_to_consistency

theorem pure_tangled_no_trace : Proves PureZFC (.imp TTTModel NoNFRefutation) := by
  apply complete
  intro M _ s h v ht
  exact ((SetAx.evBic _ _).mp (sound pure_trace_equivalence M s h v)).mp
    (sound pure_tangled_consistency M s h v ht)

theorem pure_assembly_consistency : Proves PureZFC (.imp Assembly NFConsistency) :=
  compose pure_assembly_to_tangled pure_tangled_consistency

theorem pure_assembly_no_trace : Proves PureZFC (.imp Assembly NoNFRefutation) :=
  compose pure_assembly_to_tangled pure_tangled_no_trace

theorem pure_assembly_bounds : Proves PureZFC (.imp Assembly Finite.AllBounds) := by
  apply complete
  intro M _ s h v ha
  exact sound conditional_bounds M s h v ha (sound pure_transfer M s h v)

theorem finish (assembly : Proves PureZFC Assembly) : Goal :=
  of_inputs assembly pure_transfer

end ZF.Code.Route
