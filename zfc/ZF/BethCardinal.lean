import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# Cardinal calibration of the four powerset blocks

This file works externally with Mathlib's extensional sets. The starting
set is the von Neumann ordinal ω. One block is the union of the finite
iterates of the powerset operation, exactly the operation in ZF.Beth.Block
on standard sets. No assertion of external fullness of an arbitrary model
of ZFC is needed or made.

The actual sets in this iteration need not be von Neumann levels. We give
their own cardinal calculation, an inclusion in the corresponding levels,
and a strict bound on the transitive closure of every singleton from the
last block.
-/
noncomputable section
universe u
namespace ZF.BethCardinal
open Cardinal Ordinal ZFSet
variable {a : Ordinal.{u}} {X x y : ZFSet.{u}}

/-- The nth finite powerset iterate starting with X at index zero. -/
def stage (X : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => X
  | n + 1 => (stage X n).powerset

/-- The union of one ω-block of stages. -/
def block (X : ZFSet.{u}) : ZFSet.{u} := ⋃ n : ℕ, stage X n

/-- The k consecutive blocks, starting with the set ω of finite ordinals. -/
def blocks : ℕ → ZFSet.{u}
  | 0 => (ω : Ordinal.{u}).toZFSet
  | k + 1 => block (blocks k)

/-- The least transitive set containing x as an element, i.e. TC({x}). -/
def hull (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun y => ∀ A : ZFSet.{u}, A.IsTransitive → x ∈ A → y ∈ A)
    (vonNeumann (Order.succ x.rank))

theorem mem_hull : y ∈ hull x ↔ ∀ A : ZFSet.{u}, A.IsTransitive → x ∈ A → y ∈ A :=
  ZFSet.mem_sep.trans ⟨And.right,fun e =>
    ⟨e _ (isTransitive_vonNeumann _) (mem_vonNeumann_succ x),e⟩⟩

theorem hull_least (x : ZFSet.{u}) :
    x ∈ hull x ∧ (hull x).IsTransitive ∧
      ∀ A : ZFSet.{u}, A.IsTransitive → x ∈ A → hull x ⊆ A := by
  refine ⟨mem_hull.mpr (fun _ _ e => e),?_,fun A t e _ b => mem_hull.mp b A t e⟩
  intro y hy z hz
  exact mem_hull.mpr (fun A t e => t.mem_trans hz (mem_hull.mp hy _ t e))

theorem stage_card (hx : X.card = beth a) (n : ℕ) :
    (stage X n).card = beth (a + n) := by
  induction n with
  | zero => simpa [stage] using hx
  | succ n ih => rw [stage,card_powerset,ih,Nat.cast_succ,← add_assoc,beth_add_one]

theorem stage_transitive (hx : X.IsTransitive) (n : ℕ) : (stage X n).IsTransitive := by
  induction n with
  | zero => exact hx
  | succ n ih => exact ih.powerset

theorem block_transitive (hx : X.IsTransitive) : (block X).IsTransitive :=
  IsTransitive.iUnion (stage_transitive hx)

theorem block_card (hx : X.card = beth a) : (block X).card = beth (a + ω) := by
  have lim : (⨆ n : ℕ, (stage X n).card) = beth (a + ω) := by
    simp_rw [stage_card hx]
    rw [← iSup_add_natCast, isNormal_beth.leftOrdContinuous.map_ciSup
      Ordinal.bddAbove_of_small]
  refine le_antisymm ?_ (lim.symm.le.trans iSup_card_le_card_iUnion)
  apply (Cardinal.lift_le.{0}).mp
  refine (lift_card_iUnion_le_sum_card (f := stage X)).trans ?_
  rw [sum_eq_lift_iSup_of_lift_mk_le_lift_iSup,lim]
  · rw [mk_nat]
  · rw [mk_nat,lift_aleph0,lim,Cardinal.lift_uzero]
    exact aleph0_le_beth _

theorem blocks_transitive (k : ℕ) : (blocks.{u} k).IsTransitive := by
  induction k with
  | zero => exact (isOrdinal_toZFSet _).isTransitive
  | succ k ih => exact block_transitive ih

theorem blocks_card (k : ℕ) : (blocks.{u} k).card = beth (ω * k) := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    rw [blocks,block_card ih,Nat.cast_succ,mul_add,mul_one]

theorem finite_stage_card (k n : ℕ) :
    (stage (blocks.{u} k) n).card = beth (ω * k + n) :=
  stage_card (blocks_card k) n

/-- The small transitive envelope is witnessed by one particular
finite stage of the last block. -/
theorem hereditary (k : ℕ) (hx : x ∈ blocks (k + 1)) :
    ∃ n : ℕ, hull x ⊆ stage (blocks k) n ∧
      (hull x).card ≤ beth (ω * k + n) ∧
      beth (ω * k + n : Ordinal.{u}) < beth (ω * (k + 1 : ℕ)) := by
  obtain ⟨n,hn⟩ := ZFSet.mem_iUnion.mp hx
  have sub := (hull_least x).2.2 _ (stage_transitive (blocks_transitive k) n) hn
  refine ⟨n,sub,(card_mono sub).trans_eq (finite_stage_card k n),beth_lt_beth.mpr ?_⟩
  rw [Nat.cast_add_one,mul_add,mul_one]
  exact add_lt_add_right (natCast_lt_omega0 n) _

theorem stage_subset (hx : X ⊆ V_ a) (n : ℕ) :
    stage X n ⊆ V_ (a + n) := by
  induction n with
  | zero => simpa [stage] using hx
  | succ n ih =>
    rw [stage,Nat.cast_succ,← add_assoc,vonNeumann_add_one]
    intro y hy
    exact mem_powerset.mpr (fun _ hz => ih (mem_powerset.mp hy hz))

theorem block_subset (hx : X ⊆ V_ a) : block X ⊆ V_ (a + ω) := by
  intro y hy
  obtain ⟨n,hn⟩ := ZFSet.mem_iUnion.mp hy
  have lt : a + n < a + ω := add_lt_add_right (natCast_lt_omega0 n) _
  exact vonNeumann_subset_of_le lt.le (stage_subset hx n hn)

theorem blocks_subset (k : ℕ) :
    blocks.{u} k ⊆ V_ (ω + ω * k) := by
  induction k with
  | zero => simpa [blocks] using (ω : Ordinal.{u}).toZFSet_subset_vonNeumann
  | succ k ih =>
    rw [blocks,Nat.cast_succ,mul_add,mul_one,← add_assoc]
    exact block_subset ih

/-- The ordinary case of the four-block cardinal bound. -/
theorem four :
    (blocks.{u} 4).card = beth (ω * 4) ∧
    (blocks.{u} 4).IsTransitive ∧
    (blocks.{u} 4 ⊆ V_ (ω + ω * 4)) ∧
    (V_ (ω + ω * 4) : ZFSet.{u}).card = beth (ω * 4) ∧
    ∀ x ∈ blocks.{u} 4, (hull x).card < beth (ω * 4) := by
  refine ⟨?_,blocks_transitive 4,?_,?_,?_⟩
  · simpa only [Nat.cast_ofNat] using blocks_card.{u} 4
  · simpa only [Nat.cast_ofNat] using blocks_subset.{u} 4
  · rw [card_vonNeumann,beth_eq_preBeth]
  · intro x hx
    obtain ⟨n,_,le,lt⟩ := hereditary 3 hx
    change (hull x).card < beth (ω * ((4 : ℕ) : Ordinal.{u}))
    exact le.trans_lt lt

end ZF.BethCardinal
