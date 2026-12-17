import Direct.Framework
import Direct.Locality

/-! The single-ray shifts, translations on regions, and the concrete
    extension premises of the support and locality lemmas. -/

noncomputable section
namespace Direct.Rays

open Locality
variable (R : Rays)

/-- The union of tails with one starting level per ray. -/
def region (p : ℕ → ℕ) : Set R.W := {x | p (R.ray (R.colour x)) ≤ R.lev (R.colour x)}

theorem stable (p : ℕ → ℕ) (g : R.G) (x : R.W) (h : x ∈ R.region p) :
    g • x ∈ R.region p := by
  change p _ ≤ _
  simpa only [region, Set.mem_setOf_eq, R.laws.colour_smul] using h

instance regionAction (p : ℕ → ℕ) : MulAction R.G (R.region p) where
  smul g x := ⟨g • x.val, R.stable p g x.val x.property⟩
  one_smul x := Subtype.ext (one_smul R.G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

@[simp] theorem region_smul_val (p : ℕ → ℕ) (g : R.G) (x : R.region p) :
    (g • x).val = g • x.val := rfl

theorem base_covered (p : ℕ → ℕ) : Covered R.G (R.region p) (R.region p) := by
  intro x
  refine ⟨{x.val}, Set.finite_singleton _, Set.singleton_subset_iff.mpr x.property, ?_⟩
  exact fun g h => Subtype.ext (h x.val rfl)

theorem mono_ball (p : ℕ → ℕ) (r : ℕ) :
    R.region (fun l => p l - r) ⊆ R.region (fun l => p l - (r+1)) := by
  intro x hx
  exact le_trans (Nat.sub_le_sub_left (Nat.le_succ r) _) hx

theorem separate (p : ℕ → ℕ) (r : ℕ) :
    Separate R.G (R.region (fun l => p l - r)) (R.region (fun l => p l - (r+1))) := by
  apply separate_of_graph R.laws (R.mono_ball p r) (R.stable _)
  intro x h y e
  obtain ⟨rl, lv⟩ := R.allowed _ _ (R.laws.allowed x y e)
  change p (R.ray (R.colour x)) - r ≤ R.lev (R.colour x) at h
  change p (R.ray (R.colour y)) - (r+1) ≤ R.lev (R.colour y)
  rw [← rl]
  omega

/-- Simultaneous nonnegative shift, independent across different rays. -/
def move (d : ℕ → ℕ) (x : R.W) := (R.shift^[d (R.ray (R.colour x))]) x

theorem iter_ray (n : ℕ) (x : R.W) :
    R.ray (R.colour (R.shift^[n] x)) = R.ray (R.colour x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', R.shift_col, R.next_ray, ih]

theorem iter_lev (n : ℕ) (x : R.W) :
    R.lev (R.colour (R.shift^[n] x)) = R.lev (R.colour x) + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', R.shift_col, R.next_lev, ih, Nat.add_assoc]

@[simp] theorem move_ray (d : ℕ → ℕ) (x : R.W) :
    R.ray (R.colour (R.move d x)) = R.ray (R.colour x) := R.iter_ray _ _

@[simp] theorem move_lev (d : ℕ → ℕ) (x : R.W) :
    R.lev (R.colour (R.move d x)) = R.lev (R.colour x) + d (R.ray (R.colour x)) :=
  R.iter_lev _ _

@[simp] theorem move_zero (x : R.W) : R.move (fun _ => 0) x = x := rfl

theorem move_add (d e : ℕ → ℕ) (x : R.W) :
    R.move (fun l => d l + e l) x = R.move e (R.move d x) := by
  change R.shift^[_+_] x = R.shift^[e (R.ray (R.colour (R.move d x)))] _
  rw [R.move_ray, Nat.add_comm, Function.iterate_add_apply]
  rfl

theorem move_inj (d : ℕ → ℕ) : Function.Injective (R.move d) := by
  intro x y e
  have ray := congrArg (fun z => R.ray (R.colour z)) e
  simp only [move_ray] at ray
  unfold move at e
  rw [ray] at e
  exact R.inj.iterate _ e

theorem iter_edge (n : ℕ) (x y : R.W) :
    R.edge (R.shift^[n] x) (R.shift^[n] y) ↔ R.edge x y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', R.shift_edge, ih]

theorem move_edge (d : ℕ → ℕ) (x y : R.W) :
    R.edge (R.move d x) (R.move d y) ↔ R.edge x y := by
  by_cases h : R.ray (R.colour x) = R.ray (R.colour y)
  · unfold move
    rw [h, R.iter_edge]
  · apply iff_of_false _ (fun e => h (R.allowed _ _ (R.laws.allowed x y e)).1)
    intro e
    have q := (R.allowed _ _ (R.laws.allowed _ _ e)).1
    simp only [move_ray] at q
    exact h q

theorem move_colour (d : ℕ → ℕ) (x y : R.W) (h : R.colour y = R.colour x) :
    R.colour (R.move d y) = R.colour (R.move d x) := by
  by_cases z : d (R.ray (R.colour x)) = 0
  · unfold move
    rw [h, z]
    exact h
  apply R.pos
  · rw [R.move_ray, R.move_ray, h]
  · rw [R.move_lev, R.move_lev, h]
  · rw [R.move_lev, h]
    omega

theorem forward (d : ℕ → ℕ) (B : Set R.W) : Forward R.G B (R.move d) := by
  intro F fin _ g
  have all : Forward R.G Set.univ (R.move d) :=
    forward_of_graph R.laws (R.move_inj d).injOn (fun x _ y _ => R.move_edge d x y)
      (fun _ _ _ => trivial) (fun x _ y _ => R.move_colour d x y)
  exact all F fin (Set.subset_univ _) g

theorem iter_surj (n : ℕ) (y : R.W) (h : n ≤ R.lev (R.colour y)) :
    ∃ x, R.shift^[n] x = y := by
  induction n generalizing y with
  | zero => exact ⟨y,rfl⟩
  | succ n ih =>
    obtain ⟨z,rfl⟩ := R.onto y (by omega)
    rw [R.shift_col, R.next_lev] at h
    obtain ⟨x,rfl⟩ := ih z (by omega)
    exact ⟨x,Function.iterate_succ_apply' _ _ _⟩

theorem move_surj (d : ℕ → ℕ) (y : R.W) (h : d (R.ray (R.colour y)) ≤ R.lev (R.colour y)) :
    ∃ x, R.move d x = y := by
  obtain ⟨x,e⟩ := R.iter_surj _ _ h
  have ray := R.iter_ray (d (R.ray (R.colour y))) x
  rw [e] at ray
  exact ⟨x, by unfold move; rw [← ray]; exact e⟩

theorem nonempty_vertices : Nonempty R.W := by
  obtain ⟨c⟩ := R.inhabited
  obtain ⟨x,_⟩ := R.laws.fresh ∅ Set.finite_empty c (fun _ => False)
  exact ⟨x⟩

def undo (d : ℕ → ℕ) : R.W → R.W :=
  letI := R.nonempty_vertices
  Function.invFun (R.move d)

@[simp] theorem undo_move (d : ℕ → ℕ) (x : R.W) :
    R.undo d (R.move d x) = x := by
  letI := R.nonempty_vertices
  exact Function.leftInverse_invFun (R.move_inj d) x

theorem move_undo (d : ℕ → ℕ) (y : R.W)
    (h : d (R.ray (R.colour y)) ≤ R.lev (R.colour y)) :
    R.move d (R.undo d y) = y := by
  obtain ⟨x,rfl⟩ := R.move_surj d y h
  rw [R.undo_move]


theorem translation (p d : ℕ → ℕ) :
    Translation R.edge (R.region p) (R.region (fun l => p l + d l)) (R.move d) (R.undo d) := by
  have onto (y : R.W) (h : y ∈ R.region (fun l => p l + d l)) : R.move d (R.undo d y) = y := by
    apply R.move_undo d
    exact (Nat.le_add_left _ _).trans h
  have mem (x : R.W) :
      R.move d x ∈ R.region (fun l => p l + d l) ↔ x ∈ R.region p := by
    simp only [region, Set.mem_setOf_eq, R.move_ray, R.move_lev, Nat.add_le_add_iff_right]
  refine ⟨fun {x} hx => (mem x).mpr hx, ?_, fun {x} _ => R.undo_move d x,
    fun {y} hy => onto y hy, fun x _ y _ => R.move_edge d x y⟩
  intro y hy
  apply (mem _).mp
  rw [onto y hy]
  exact hy

def baseEquiv (p d : ℕ → ℕ) :
    R.region p ≃ R.region (fun l => p l + d l) where
  toFun x := ⟨R.move d x.val, (R.translation p d).maps x.property⟩
  invFun y := ⟨R.undo d y.val, (R.translation p d).inverse_maps y.property⟩
  left_inv x := Subtype.ext (R.undo_move d x.val)
  right_inv y := Subtype.ext ((R.translation p d).right_inv y.property)

@[simp] theorem baseEquiv_val (p d : ℕ → ℕ) (x : R.region p) :
    (R.baseEquiv p d x).val = R.move d x.val := rfl

@[simp] theorem baseEquiv_symm_val (p d : ℕ → ℕ)
    (x : R.region (fun l => p l + d l)) :
    ((R.baseEquiv p d).symm x).val = R.undo d x.val := rfl

theorem base_along (p d : ℕ → ℕ) :
    Along R.G (R.region p) (R.move d) (R.baseEquiv p d) := by
  intro x F fin _ h g k e
  have s : Supports R.G F x.val := fun m hm => congrArg Subtype.val (h m hm)
  exact Subtype.ext (e x.val (vertex_mem R.laws fin s))

theorem base_along_inverse (p d : ℕ → ℕ) :
    Along R.G (R.region (fun l => p l + d l)) (R.undo d) (R.baseEquiv p d).symm := by
  intro x F fin _ h g k e
  have s : Supports R.G F x.val := fun m hm => congrArg Subtype.val (h m hm)
  exact Subtype.ext (e x.val (vertex_mem R.laws fin s))

theorem tail_translation (p d : ℕ → ℕ) (t : ℕ) (h : ∀ l, 0 < d l → t ≤ p l) :
    Translation R.edge (R.region (fun l => p l - t)) (R.region (fun l => p l + d l - t))
      (R.move d) (R.undo d) := by
  have e : (fun l => p l + d l - t) = (fun l => p l - t + d l) := by
    funext l
    have := h l
    omega
  rw [e]
  exact R.translation _ d

/-- On a ray changed by the shift, every vertex of the source
    interior is at a positive level. -/
theorem joint (p d : ℕ → ℕ) (r : ℕ) (h : ∀ l, 0 < d l → r+1 ≤ p l) :
    Joint R.G (R.region (fun l => p l - r)) (R.region (fun l => p l - (r+1))) (R.move d) := by
  apply (R.tail_translation p d (r+1) h).joint R.laws (R.mono_ball p r)
    (R.stable _) (R.stable _)
  intro x hx y _ col
  have ray := congrArg R.ray col
  have lev := congrArg R.lev col
  simp only [move_ray] at ray
  simp only [move_lev, ray, Nat.add_right_cancel_iff] at lev
  by_cases hd : d (R.ray (R.colour x)) = 0
  · unfold move at col
    rw [ray, hd] at col
    exact col
  apply R.pos _ _ ray lev
  rw [lev]
  have hb := h _ (Nat.pos_of_ne_zero hd)
  change p (R.ray (R.colour x)) - r ≤ R.lev (R.colour x) at hx
  omega

theorem joint_inverse (p d : ℕ → ℕ) (r : ℕ) (h : ∀ l, 0 < d l → r+1 ≤ p l) :
    Joint R.G (R.region (fun l => p l + d l - r))
      (R.region (fun l => p l + d l - (r+1))) (R.undo d) := by
  have t := R.tail_translation p d (r+1) h
  have b := R.mono_ball (fun l => p l + d l) r
  apply t.symm.joint R.laws b (R.stable _) (R.stable _)
  intro x hx y hy col
  have e := R.move_colour d _ _ col
  rw [t.right_inv hy, t.right_inv (b hx)] at e
  exact e

end Direct.Rays
