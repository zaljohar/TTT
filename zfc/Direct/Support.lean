import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/-! Finite supports on an arbitrary group action with a separate sort of vertices. -/
namespace Direct
noncomputable section
open scoped Pointwise
universe u
def Supports (G : Type u) {W X : Type u} [Group G] [MulAction G W] [MulAction G X]
    (F : Set W) (x : X) : Prop :=
  ∀ g : G, (∀ w ∈ F, g • w = w) → g • x = x

def HasSupport (G W : Type u) {X : Type u} [Group G] [MulAction G W] [MulAction G X]
    (x : X) : Prop := ∃ F : Set W, F.Finite ∧ Supports G F x

abbrev SPow (G W X : Type u) [Group G] [MulAction G W] [MulAction G X] :=
  {s : Set X // HasSupport G W s}

variable {G W X : Type u} [Group G] [MulAction G W] [MulAction G X]

theorem Supports.smul {x : X} {F : Set W} (hf : Supports G F x) (g : G) :
    Supports G (g • F) (g • x) := by
  intro h hh
  have t := hf (g⁻¹ * h * g) (by
    intro w hw
    rw [mul_smul, mul_smul, hh _ (Set.smul_mem_smul_set hw), inv_smul_smul])
  simpa only [mul_smul, smul_inv_smul] using congrArg (g • ·) t

theorem Supports.agree {x : X} {F : Set W} (hf : Supports G F x) {g h : G}
    (a : ∀ w ∈ F, g • w = h • w) : g • x = h • x := by
  have t := hf (h⁻¹ * g) (by
    intro w hw
    rw [mul_smul, a w hw, inv_smul_smul])
  simpa only [mul_smul, smul_inv_smul] using congrArg (h • ·) t

theorem HasSupport.smul {x : X} (hf : HasSupport G W x) (g : G) :
    HasSupport G W (g • x) := by
  obtain ⟨F, hF, hs⟩ := hf
  exact ⟨g • F, hF.image (fun w => g • w), hs.smul g⟩

instance spowAction : MulAction G (SPow G W X) where
  smul g s := ⟨g • s.val, s.property.smul g⟩
  one_smul s := Subtype.ext (one_smul G s.val)
  mul_smul g h s := Subtype.ext (mul_smul g h s.val)

@[simp] theorem spow_val_smul (g : G) (s : SPow G W X) :
    (g • s).val = g • s.val := rfl

@[simp] theorem spow_mem_smul (g : G) (s : SPow G W X) (x : X) :
    g • x ∈ (g • s).val ↔ x ∈ s.val := Set.smul_mem_smul_set_iff

theorem spow_support (s : SPow G W X) : HasSupport G W s := by
  obtain ⟨F,hF,h⟩ := s.property
  exact ⟨F,hF,fun g hg => Subtype.ext (h g hg)⟩
end
end Direct
