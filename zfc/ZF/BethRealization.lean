import ZF.BethCalibration

/-!
# A concrete bounded realization of the four-block formula

The type of all ZFSet.{0} objects lives in Type 1. Restricting to a set
and using its small copy gives the Type 0 carrier required by ZF.Str. We
use one additional ω of rank above the bound so that pair and powerset
operations are total. No satisfaction of ZFC is asserted for this level.
-/
noncomputable section
namespace ZF.BethCalibration
open Stage Cardinal Ordinal ZFSet
open BethCardinal (stage block blocks)
variable {M : Type} {s : Str M} {e : M → ZFSet.{0}}
variable {A B F : M}

/-- The actual function graph of finite powerset iteration. -/
def iteration (X : ZFSet.{0}) :=
  ZFSet.range fun n : ℕ => ZFSet.pair (num n) (stage X n)

theorem num_inj : Function.Injective num :=
  fun _ _ h => Nat.cast_injective (R := Ordinal.{0}) (toZFSet_injective h)

theorem stage_mem (X : ZFSet.{0}) (n : ℕ) : stage X n ∈ block X :=
  ZFSet.mem_iUnion.mpr ⟨n+1,mem_powerset.mpr (fun _ h => h)⟩

theorem Realizes.iteration (r : Realizes s e) (eb : e B = block (e A))
    (ef : e F = BethCalibration.iteration (e A)) :
    Iterates s A (Ray.PowerStep s) F := by
  have spec (i Y) {n : ℕ} (ei : e i = num n) :
      Graph s F i Y ↔ e Y = stage (e A) n := by
    rw [Graph,r.mem,r.pair,ef,BethCalibration.iteration,ZFSet.mem_range,ei]
    constructor
    · rintro ⟨k,eq⟩
      obtain ⟨eq₁,eq₂⟩ := ZFSet.pair_inj.mp eq
      exact num_inj eq₁ ▸ eq₂.symm
    · intro eq
      exact ⟨n,ZFSet.pair_inj.mpr ⟨rfl,eq.symm⟩⟩
  have lift_stage (n) : ∃ Y, e Y = stage (e A) n :=
    r.down (A := B) (eb.symm ▸ stage_mem (e A) n)
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    have he := r.mem.mp hz
    rw [ef,BethCalibration.iteration,ZFSet.mem_range] at he
    obtain ⟨n,eq⟩ := he
    obtain ⟨i,ei⟩ := r.nat_image n
    obtain ⟨X,ex⟩ := lift_stage n
    exact ⟨i,X,r.standard_num.mpr ⟨n,ei⟩,r.inj (by rw [r.pair,ei,ex,eq])⟩
  · intro i ni
    obtain ⟨n,ei⟩ := r.standard_num.mp ni
    obtain ⟨X,ex⟩ := lift_stage n
    exact ⟨X,fun Y => (spec i Y ei).trans (by rw [← ex,r.inj.eq_iff])⟩
  · intro Y
    exact (spec s.zero Y (r.zero.trans num_zero.symm)).trans r.inj.eq_iff
  · intro i j X Y ni sj ix
    obtain ⟨n,ei⟩ := r.standard_num.mp ni
    have ej : e j = num (n+1) := by rw [r.succ.mp sj,ei,num_next]
    rw [spec _ _ ej,r.power_iff,(spec _ _ ei).mp ix,stage]

theorem Realizes.block_of (r : Realizes s e) (eb : e B = block (e A))
    (ef : e F = BethCalibration.iteration (e A)) : Beth.Block s A B := by
  have it := r.iteration eb ef
  refine ⟨F,it,fun x => ?_⟩
  rw [r.mem,eb,block,ZFSet.mem_iUnion]
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨i,ei⟩ := r.nat_image n
    have ni := r.standard_num.mpr ⟨n,ei⟩
    obtain ⟨Y,hY⟩ := it.2.1 _ ni
    have iy := (hY _).mpr rfl
    exact ⟨i,Y,ni,iy,r.mem.mpr (by rw [(r.reads_stage it ei).mp iy]; exact hn)⟩
  · rintro ⟨i,Y,ni,iy,xy⟩
    obtain ⟨n,ei⟩ := r.standard_num.mp ni
    exact ⟨n,(r.reads_stage it ei).mp iy ▸ r.mem.mp xy⟩

namespace Concrete

def bound : Ordinal.{0} := ω + ω * 4
def level : Ordinal.{0} := bound + ω
def universeSet : ZFSet.{0} := V_ level
abbrev World : Type := Shrink.{0} ↥universeSet

def val (x : World) : ZFSet.{0} := ((equivShrink ↥universeSet).symm x).val
def rep (x : ZFSet.{0}) (hx : x ∈ universeSet) : World :=
  equivShrink ↥universeSet ⟨x,hx⟩

theorem read (x : ZFSet.{0}) (hx : x ∈ universeSet) : val (rep x hx) = x := by
  simp [val,rep]

theorem val_mem (x) : val x ∈ universeSet := ((equivShrink ↥universeSet).symm x).property

theorem small_bound : bound < level := by
  simp [level]

theorem omega_le : (ω : Ordinal.{0}) ≤ bound := le_self_add

theorem limit : Order.IsSuccLimit level := isSuccLimit_add _ isSuccLimit_omega0

theorem empty_mem : (∅ : ZFSet.{0}) ∈ universeSet := by
  rw [universeSet,mem_vonNeumann,rank_empty]
  exact omega0_pos.trans_le (omega_le.trans small_bound.le)

theorem omega_mem : (ω : Ordinal.{0}).toZFSet ∈ universeSet := by
  rw [universeSet,mem_vonNeumann,rank_toZFSet]
  exact omega_le.trans_lt small_bound

theorem pair_mem {x y : ZFSet.{0}} (hx : x ∈ universeSet) (hy : y ∈ universeSet) :
    ZFSet.pair x y ∈ universeSet := by
  have xlt := mem_vonNeumann.mp hx
  have ylt := mem_vonNeumann.mp hy
  rw [universeSet,mem_vonNeumann,ZFSet.pair,rank_pair,rank_singleton,rank_pair]
  exact max_lt (limit.succ_lt (limit.succ_lt xlt))
    (limit.succ_lt (max_lt (limit.succ_lt xlt) (limit.succ_lt ylt)))

def structureOn : Str World where
  mem x y := val x ∈ val y
  zero := rep ∅ empty_mem
  pair x y := rep _ (pair_mem (val_mem x) (val_mem y))

theorem realization : Realizes structureOn val := by
  refine ⟨?_,Iff.rfl,read _ _,fun _ _ => read _ _,?_,?_,⟨_,read _ omega_mem⟩⟩
  · intro x y he
    exact (equivShrink ↥universeSet).symm.injective (Subtype.ext he)
  · intro A y hy
    exact ⟨_,read y ((isTransitive_vonNeumann _).mem_trans hy (val_mem A))⟩
  · intro A Y sub
    exact ⟨_,read Y (mem_vonNeumann_of_subset sub (val_mem A))⟩

theorem cap (k : ℕ) (hk : k ≤ 4) : blocks k ⊆ V_ bound := by
  have le : ω + ω * k ≤ bound :=
    add_le_add_right (mul_le_mul_right (Nat.cast_le.mpr hk) _) _
  exact fun _ hx => vonNeumann_subset_of_le le (BethCardinal.blocks_subset k hx)

theorem contained (k : ℕ) (hk : k ≤ 4) : blocks k ∈ universeSet :=
  mem_vonNeumann.mpr ((subset_vonNeumann.mp (cap k hk)).trans_lt small_bound)

theorem two_powers : ((V_ bound).powerset).powerset ∈ universeSet := by
  rw [universeSet,mem_vonNeumann,rank_powerset,rank_powerset,rank_vonNeumann]
  exact limit.succ_lt (limit.succ_lt small_bound)

theorem tagged {x y : ZFSet.{0}} (hx : x ∈ V_ bound) (hy : y ∈ V_ bound) :
    ZFSet.pair x y ∈ ((V_ bound).powerset).powerset := by
  apply mem_powerset.mpr
  intro t ht
  apply mem_powerset.mpr
  intro z hz
  rcases mem_pair.mp ht with rfl|rfl
  · exact (mem_singleton.mp hz).symm ▸ hx
  · rcases mem_pair.mp hz with rfl|rfl
    · exact hx
    · exact hy

theorem iteration_mem {X : ZFSet.{0}} (hx : block X ⊆ V_ bound) :
    iteration X ∈ universeSet := by
  apply mem_vonNeumann_of_subset _ two_powers
  intro z hz
  obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hz
  exact tagged (mem_vonNeumann.mpr (by
    rw [num,rank_toZFSet]
    exact (natCast_lt_omega0 _).trans_le omega_le)) (hx (stage_mem X n))

def atBlock (k : ℕ) (hk : k ≤ 4) := rep _ (contained k hk)

theorem readBlock (k : ℕ) (hk : k ≤ 4) : val (atBlock k hk) = blocks k :=
  read _ _

theorem next (k : ℕ) (hk : k + 1 ≤ 4) :
    Beth.Block structureOn (atBlock k (Nat.le_of_succ_le hk)) (atBlock (k+1) hk) := by
  let F := rep _ (iteration_mem (X := blocks k) (cap (k+1) hk))
  apply realization.block_of (F := F)
  · rw [readBlock,readBlock,blocks]
  · rw [readBlock]
    exact read _ _

theorem four :
    Beth.Four structureOn (atBlock 0 (by decide)) (atBlock 1 (by decide))
      (atBlock 2 (by decide)) (atBlock 3 (by decide)) (atBlock 4 (by decide)) :=
  ⟨realization.omega_iff.mpr (readBlock 0 _),next 0 (by decide),next 1 (by decide),
    next 2 (by decide),next 3 (by decide)⟩

theorem identity_on {Y : World} (small : val Y ⊆ V_ bound) :
    ∃ f, ∀ a b, Graph structureOn f a b ↔ structureOn.mem a Y ∧ a = b := by
  let R := ZFSet.sep (fun z => ∃ t ∈ val Y, z = ZFSet.pair t t)
    ((V_ bound).powerset).powerset
  have sub : R ⊆ ((V_ bound).powerset).powerset := fun _ e => (mem_sep.mp e).1
  obtain ⟨f,ef⟩ := show ∃ f, val f = R from
    ⟨_,read _ (mem_vonNeumann_of_subset sub two_powers)⟩
  refine ⟨f,fun a b => ?_⟩
  rw [Graph,realization.mem,realization.pair,ef,realization.mem]
  constructor
  · intro e
    obtain ⟨_,t,ht,eq⟩ := mem_sep.mp e
    obtain ⟨eq₁,eq₂⟩ := ZFSet.pair_inj.mp eq
    exact ⟨eq₁.symm ▸ ht,realization.inj (eq₁.trans eq₂.symm)⟩
  · rintro ⟨ha,rfl⟩
    exact mem_sep.mpr ⟨tagged (small ha) (small ha),val a,ha,rfl⟩

theorem hereditary (x : World) (hx : structureOn.mem x (atBlock 4 (by decide))) :
    Beth.Hereditary structureOn (atBlock 3 (by decide)) x := by
  obtain ⟨F,it,lv⟩ := four.2.2.2.2
  obtain ⟨i,Y,ni,iy,xy⟩ := (lv _).mp hx
  obtain ⟨n,ei⟩ := realization.standard_num.mp ni
  have ey := (realization.reads_stage it ei).mp iy
  rw [readBlock] at ey
  have tr : (val Y).IsTransitive := by
    rw [ey]
    exact BethCardinal.stage_transitive (BethCardinal.blocks_transitive _) _
  have ty : Tr structureOn Y :=
    fun _ _ ha hb => realization.mem.mpr (tr.mem_trans (realization.mem.mp hb)
      (realization.mem.mp ha))
  have small : val Y ⊆ V_ bound := by
    rw [ey]
    exact fun _ h => cap 4 (by decide) (ZFSet.mem_iUnion.mpr ⟨n,h⟩)
  obtain ⟨f,hf⟩ := identity_on small
  refine ⟨F,i,Y,Y,it,ni,iy,ty,xy,f,fun a ha => ⟨a,ha,(hf _ _).mpr ⟨ha,rfl⟩⟩,?_⟩
  intro a b u v _ _ _ _ au bv
  rw [((hf _ _).mp au).2,((hf _ _).mp bv).2]

/-- A concrete example with every member of the fourth block satisfying
the same internal hereditary predicate used to bound the witnesses. -/
theorem example_calibration :
    ∃ (N B C D L : World), Beth.Four structureOn N B C D L ∧
      val L = blocks 4 ∧ (val L).card = beth (ω * 4) ∧
      (∀ x, structureOn.mem x L → Beth.Hereditary structureOn D x) ∧
      ∀ x, Beth.Hereditary structureOn D x →
        (BethCardinal.hull (val x)).card < beth (ω * 4) := by
  obtain ⟨eq,card,small⟩ := realization.calibration four
  exact ⟨_,_,_,_,_,four,eq,card,hereditary,small⟩

end Concrete
end ZF.BethCalibration
