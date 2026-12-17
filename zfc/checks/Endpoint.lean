import ZF.EndToEnd

/-! Minimal check, independent of the comparison proof and the calibration in Mathlib sets. -/

open ZF
example : Proves PureZFC Code.Route.Assembly := Code.Route.pure_assembly
example : Proves PureZFC Code.Route.Transfer := Code.Route.pure_transfer
example : Proves PureZFC Code.NFConsistency := Code.Route.zfc_con_nf
example : Proves PureZFC Beth.Construction := Beth.pure_construction
example : Proves PureZFC Beth.BoundedExistence := Beth.pure_bounded_model
example : Proves PureZFC Code.NFConsistency := ZF.zfc_proves_con_nf
example : Proves PureZFC Code.NoNFRefutation := Beth.zfc_no_nf_refutation
example : Proves PureZFC Code.Finite.AllBounds := Code.Route.zfc_all_bounds
example : ∃ A : List Form, (∀ q ∈ A, PureZFC q) ∧
    Proves (fun q => q ∈ A) Code.NFConsistency := Beth.finite_zfc_con_nf

#check ZF.end_to_end
#print ZF.zfc_proves_con_nf
#print ZF.Code.Route.zfc_con_nf
#print axioms ZF.zfc_proves_con_nf
#print axioms ZF.Code.Route.zfc_con_nf
#print axioms ZF.end_to_end

/-- An additional external check. A refutation in the concrete NF calculus
would give a finite ZFC refutation. The only NF consistency proof used here
is the bounded internal one. -/
theorem refutation_transfer (bad : Direct.DB.Derives [] .bot) : Proves PureZFC .bot := by
  apply (pure_iff .bot).mpr
  apply complete
  intro M _ s h v
  have p := (pure_iff Code.conSentence.form).mp ZF.zfc_proves_con_nf
  have c := (Code.conSentence.correct s v).mp (sound p M s h v)
  exact c.external (Code.ModelsFree h) bad

theorem relative_consistency (zfc : ¬ Proves PureZFC .bot) : ¬ Direct.DB.Derives [] .bot :=
  fun bad => zfc (refutation_transfer bad)

#check relative_consistency
#print axioms relative_consistency
