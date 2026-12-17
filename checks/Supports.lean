import Direct.Rays
import Direct.CodeTower

/-! Probe the exact support radius and the intersection property.
Use concrete vertices for the lower bound on every radius. -/
namespace SupportAudit
open Direct Direct.Locality Direct.Profile
noncomputable abbrev R := realRays

/-- Every positive rank has an object that requires a support
vertex outside the preceding ball. -/
theorem sharp_radius (n : ℕ) :
    ∃ y : R.Rank ∅ (n+1),
      (∃ F : Set R.W, F.Finite ∧ F ⊆ R.ball ∅ (n+1) ∧ Supports R.G F y) ∧
      ¬ ∃ F : Set R.W, F.Finite ∧ F ⊆ R.ball ∅ n ∧ Supports R.G F y := by
  let c : R.C := (Sum.inl (n+2,1) : Realization.Palette)
  have rc : R.ray c = n+2 := rfl
  have lc : R.lev c = 1 := rfl
  obtain ⟨x,_,hx,_⟩ := R.laws.fresh ∅ Set.finite_empty c (fun _ => False)
  have home : x ∈ R.ball ∅ (n+1) := by
    change p ∅ (R.ray (R.colour x)) - (n+1) ≤ R.lev (R.colour x)
    rw [hx,rc,lc,p_empty]
    omega
  have out : x ∉ R.ball ∅ n := by
    intro h
    change p ∅ (R.ray (R.colour x)) - n ≤ R.lev (R.colour x) at h
    rw [hx,rc,lc,p_empty] at h
    omega
  obtain ⟨code, inj, equiv⟩ := R.rankCode ∅ (n+1)
  let z : R.ball ∅ (n+1) := ⟨x,home⟩
  refine ⟨code z, R.covered ∅ (n+1) _, ?_⟩
  rintro ⟨F,ff,fb,s⟩
  have sx : Supports R.G F x := by
    intro g hg
    let w : R.ball ∅ (n+1) := ⟨g • x,R.stable _ _ _ home⟩
    exact congrArg Subtype.val (inj ((equiv g z w rfl).trans (s g hg)))
  exact out (fb (vertex_mem R.laws ff sx))

/-- Direct proof of the manuscript's subgroup intersection statement.
The delivery itself only needs the one-point deletion lemma. -/
theorem intersection (H : Subgroup R.G) (S T : Set R.W) (fs : S.Finite) (ft : T.Finite)
    (hs : Coding.FixSupport S H) (ht : Coding.FixSupport T H) :
    Coding.FixSupport (S ∩ T) H := by
  classical
  have delete (U : Set R.W) (fu : U.Finite) (hu : U ⊆ S \ T) :
      Coding.FixSupport (S \ U) H := by
    induction U, fu using Set.Finite.induction_on with
    | empty => simpa using hs
    | @insert x U hx _ ih =>
      have old := ih (fun z hz => hu (Or.inr hz))
      have xx := hu (Or.inl rfl : x ∈ insert x U)
      have h := Coding.delete_one R.laws (fs.sdiff (t := U)) ft old ht
        (x := x) ⟨xx.1,hx⟩ xx.2
      have eq : S \ insert x U = (S \ U) \ {x} := by ext; simp; tauto
      exact eq.symm ▸ h
  have eq : S \ (S \ T) = S ∩ T := by ext; simp
  exact eq ▸ delete (S \ T) (fs.sdiff (t := T)) Set.Subset.rfl

#print axioms sharp_radius
#print axioms intersection
end SupportAudit
