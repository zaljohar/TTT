import Prop87.Sets

/-!
# The graph data in the bounded interpretation

The colours are collected from the first block.  A fixed finite slice
then stays below the limit rank `bound` by closure under products,
powersets and finite unions.  Collecting the slices and tagging their
graphs uses only the additional finite ranks available in `universeSet`.
-/
noncomputable section
namespace ZF.TypeCardinal
open BethCalibration BethCalibration.Concrete BethCardinal Ordinal ZFSet

theorem prod_in {a : Ordinal.{0}} (h : Order.IsSuccLimit a)
    {x y : ZFSet.{0}} (hx : x ∈ V_ a) (hy : y ∈ V_ a) : ZFSet.prod x y ∈ V_ a := by
  let b := max x.rank y.rank
  have hb : b < a := max_lt (mem_vonNeumann.mp hx) (mem_vonNeumann.mp hy)
  have box : ((V_ b).powerset).powerset ∈ V_ a := by
    rw [mem_vonNeumann,rank_powerset,rank_powerset,rank_vonNeumann]
    exact h.succ_lt (h.succ_lt hb)
  apply mem_vonNeumann_of_subset _ box
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_prod.mp hz
  have eu : u ∈ V_ b := mem_vonNeumann.mpr ((rank_lt_of_mem hu).trans_le (le_max_left _ _))
  have ev : v ∈ V_ b := mem_vonNeumann.mpr ((rank_lt_of_mem hv).trans_le (le_max_right _ _))
  apply mem_powerset.mpr
  intro t ht
  apply mem_powerset.mpr
  intro p hp
  rcases mem_pair.mp ht with rfl|rfl
  · exact (mem_singleton.mp hp).symm ▸ eu
  · rcases mem_pair.mp hp with rfl|rfl
    · exact eu
    · exact ev

private theorem singleton_in {a : Ordinal.{0}} (h : Order.IsSuccLimit a)
    {x : ZFSet.{0}} (hx : x ∈ V_ a) : ({x} : ZFSet.{0}) ∈ V_ a := by
  rw [mem_vonNeumann,rank_singleton]
  exact h.succ_lt (mem_vonNeumann.mp hx)

private theorem bound_limit : Order.IsSuccLimit bound := by
  rw [bound,show (4 : Ordinal.{0}) = 3 + 1 by rfl,mul_add,mul_one]
  exact isSuccLimit_add _ (isSuccLimit_add _ isSuccLimit_omega0)

private theorem first_lt : (ω + ω : Ordinal.{0}) < bound := by
  apply add_lt_add_right
  simp

private theorem in_first (n : ℕ) : stage N n ∈ V_ (ω + ω) := by
  have sub : block N ⊆ V_ (ω + ω) := by simpa [blocks,N] using blocks_subset.{0} 1
  exact sub (stage_mem N n)

private theorem num_first (n : ℕ) : num n ∈ V_ (ω + ω) :=
  (isTransitive_vonNeumann _).mem_trans (num_mem n) (in_first 0)

private theorem palette_bound : palette ∈ V_ bound := by
  have h := isSuccLimit_add (ω : Ordinal.{0}) isSuccLimit_omega0
  have he : (∅ : ZFSet.{0}) ∈ V_ (ω + ω) := num_zero ▸ num_first 0
  have hp : ZFSet.pair ∅ ∅ ∈ V_ (ω + ω : Ordinal.{0}) := by
    rw [mem_vonNeumann,ZFSet.pair,rank_pair,rank_singleton,rank_pair]
    have lt := h.succ_lt (mem_vonNeumann.mp he)
    exact max_lt (h.succ_lt lt) (h.succ_lt (max_lt lt lt))
  have hb : basic ∈ V_ (ω + ω) :=
    prod_in h (singleton_in h he) (prod_in h (in_first 0) (in_first 0))
  have hx (n : ℕ) : extra n ∈ V_ (ω + ω) :=
    prod_in h (singleton_in h hp) (prod_in h (singleton_in h (num_first _)) (in_first _))
  apply mem_vonNeumann_of_subset _ (vonNeumann_mem_of_lt first_lt)
  intro c hc
  rcases mem_union.mp hc with hc|hc
  · exact (isTransitive_vonNeumann _).mem_trans hc hb
  · obtain ⟨n,hn⟩ := ZFSet.mem_iUnion.mp hc
    exact (isTransitive_vonNeumann _).mem_trans hn (hx n)

private theorem num_bound (t : ℕ) : num t ∈ V_ bound :=
  vonNeumann_subset_of_le first_lt.le (num_first t)

private theorem points_bound (t : ℕ) {D : ZFSet.{0}} (hd : D ∈ V_ bound) :
    points t D ∈ V_ bound := by
  have hp : D.powerset ∈ V_ bound := by
    rw [mem_vonNeumann,rank_powerset]
    exact bound_limit.succ_lt (mem_vonNeumann.mp hd)
  exact prod_in bound_limit (singleton_in bound_limit (num_bound t))
    (prod_in bound_limit palette_bound (prod_in bound_limit hd hp))

theorem address_bound (t : ℕ) : address t ∈ V_ bound := by
  induction t with
  | zero => exact vonNeumann_subset_of_le first_lt.le (in_first 0)
  | succ t ih =>
    rw [address,mem_vonNeumann,rank_union]
    exact max_lt (mem_vonNeumann.mp ih) (mem_vonNeumann.mp (points_bound t ih))

theorem slice_bound (t : ℕ) : slice t ∈ V_ bound :=
  points_bound t (address_bound t)

theorem palette_mem : palette ∈ universeSet :=
  vonNeumann_subset_of_le small_bound.le palette_bound

theorem carrier_mem : carrier ∈ universeSet := by
  apply mem_vonNeumann_of_subset _ (vonNeumann_mem_of_lt small_bound)
  intro x hx
  obtain ⟨t,ht⟩ := ZFSet.mem_iUnion.mp hx
  exact (isTransitive_vonNeumann _).mem_trans ht (slice_bound t)

private theorem graph_mem {f : ℕ → ZFSet.{0}} (hf : ∀ n, f n ∈ V_ bound) :
    ZFSet.range (fun n : ℕ => ZFSet.pair (num n) (f n)) ∈ universeSet := by
  apply mem_vonNeumann_of_subset _ two_powers
  intro z hz
  obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hz
  exact tagged (num_bound n) (hf n)

theorem addrGraph_mem :
    ZFSet.range (fun n : ℕ => ZFSet.pair (num n) (address n)) ∈ universeSet :=
  graph_mem address_bound

theorem sliceGraph_mem :
    ZFSet.range (fun n : ℕ => ZFSet.pair (num n) (slice n)) ∈ universeSet :=
  graph_mem slice_bound

end ZF.TypeCardinal
