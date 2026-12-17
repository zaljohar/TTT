import Direct.Framework
import Direct.Chains
import Direct.Locality

/-! Ranks of a chain, using a bundled action so the next rank computes definitionally. -/
namespace Direct
open scoped Pointwise
noncomputable section

structure Space (G : Type) [Group G] where
  X : Type
  [act : MulAction G X]
attribute [instance] Space.act

variable {G W : Type} [Group G] [MulAction G W]

def Space.iter (W : Type) [MulAction G W] (A : Space G) : ℕ → Space G
  | 0 => A
  | t+1 => ⟨SPow G W (iter W A t).X⟩

abbrev Space.T (W : Type) [MulAction G W] (A : Space G) (n : ℕ) := (A.iter W n).X

variable (W) (A : Space G)

def Space.inc (n : ℕ) (x : A.T W n) (y : A.T W (n+1)) : Prop :=
  x ∈ (show SPow G W (A.T W n) from y).val

theorem Space.extensional (n : ℕ) (y z : A.T W (n+1))
    (h : ∀ x, A.inc W n x y ↔ A.inc W n x z) : y = z :=
  Subtype.ext (Set.ext h)

theorem Space.inc_smul (n : ℕ) (g : G) (x : A.T W n) (y : A.T W (n+1)) :
    A.inc W n (g • x) (g • y) ↔ A.inc W n x y :=
  Set.smul_mem_smul_set_iff

def Space.asChain (c : ∀ n, W ≃ A.T W n)
    (hn : ∀ n, ∀ x : A.T W n, HasSupport G W x) : Chain G W where
  rel n x y := A.inc W n (c n x) (c (n+1) y)
  act n g := (c n).trans ((MulAction.toPerm g).trans (c n).symm)
  supp n x := by
    obtain ⟨F, fin, hf⟩ := hn n (c n x)
    refine ⟨F, fin, fun g hg => ?_⟩
    exact (congrArg (c n).symm (hf g hg)).trans ((c n).symm_apply_apply x)
  stable n g x y := by
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, MulAction.toPerm_apply]
    exact A.inc_smul W n g _ _
  ext n y z h := by
    apply (c (n+1)).injective
    apply A.extensional W n
    intro x
    obtain ⟨x, rfl⟩ := (c n).surjective x
    exact h x
  close n P F fin h := by
    let s : Set (A.T W n) := {x | P ((c n).symm x)}
    have hs : Supports G F s := by
      intro g hg
      ext z
      obtain ⟨x, rfl⟩ := (MulAction.toPerm g).surjective z
      change g • x ∈ g • s ↔ g • x ∈ s
      rw [Set.smul_mem_smul_set_iff]
      have h' := h g hg ((c n).symm x)
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply, MulAction.toPerm_apply] at h'
      exact h'.symm
    let y : SPow G W (A.T W n) := ⟨s, F, fin, hs⟩
    refine ⟨(c (n+1)).symm y, fun x => ?_⟩
    erw [Equiv.apply_symm_apply]
    change P ((c n).symm (c n x)) ↔ P x
    rw [Equiv.symm_apply_apply]

end
end Direct
