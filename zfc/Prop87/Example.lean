import Prop87.Level
import Prop87.ReadGraph

/-!
# An actual instance of the existing graph specification

Construct the data of Ray.Built in BethCalibration.Concrete.World.
This is a bounded interpretation of the graph predicates, with no
assumption that the containing rank level satisfies all of ZFC.
-/
noncomputable section
namespace ZF.TypeCardinal
open ZFSet BethCalibration BethCalibration.Concrete Stage
variable {M : Type} {s : Str M} {e : M → ZFSet.{0}}
variable {A B C D F I J S W X : M}

private theorem earlier {z : ZFSet.{0}} (t : ℕ) :
    z ∈ address t ↔ z ∈ N ∨ ∃ j < t, z ∈ slice j := by
  induction t with
  | zero => simp [address]
  | succ t ih =>
    change z ∈ address t ∪ slice t ↔ _
    rw [mem_union,ih]
    constructor
    · rintro ((h|⟨j,hj,h⟩)|h)
      · exact .inl h
      · exact .inr ⟨j,Nat.lt_succ_of_lt hj,h⟩
      · exact .inr ⟨t,Nat.lt_succ_self _,h⟩
    · rintro (h|⟨j,hj,h⟩)
      · exact .inl (.inl h)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact .inl (.inr ⟨j,lt,h⟩)
      · exact .inr h

variable (r : Realizes s e)
include r

private theorem addr_spec (en : e A = N) (ec : e C = palette)
    (it : Iterates s A (Ray.AddressStep s C) F) : Ray.AddressSpec s A C F := by
  intro i D hi g x
  obtain ⟨t,ei⟩ := omega_cases (en ▸ r.mem.mp hi : e i ∈ N)
  rw [r.mem,(reads_address r en ec it ei).mp g,earlier,r.mem,en]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j,hj,hx⟩
    obtain ⟨b,eb⟩ := r.nat_image j
    obtain ⟨y,hy,p⟩ := (reads_time r en ec it eb _).mp hx
    exact ⟨b,r.mem.mpr (by rw [eb,ei,num_lt]; exact hj),r.inj hy ▸ p⟩
  · rintro ⟨b,hb,hx⟩
    obtain ⟨j,hj,eb⟩ := below_num (ei ▸ r.mem.mp hb : e b ∈ num t)
    exact ⟨j,hj,(reads_time r en ec it eb _).mpr ⟨x,rfl,hx⟩⟩

/-- Reading a represented graph of a sequence requires no replacement
inside the interpreting structure. -/
private theorem table {f : ℕ → ZFSet.{0}}
    (ef : e F = ZFSet.range (fun n => ZFSet.pair (num n) (f n)))
    {t : ℕ} (ei : e I = num t) : Graph s F I X ↔ e X = f t := by
  rw [Graph,r.mem,r.pair,ef,mem_range,ei]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨h,eq⟩ := pair_inj.mp hk
    exact num_inj h ▸ eq.symm
  · intro eq
    exact ⟨t,pair_inj.mpr ⟨rfl,eq.symm⟩⟩

private theorem table_entry {f : ℕ → ZFSet.{0}}
    (ef : e F = ZFSet.range (fun n => ZFSet.pair (num n) (f n))) (t : ℕ) :
    ∃ y, e y = f t := by
  have hp : ZFSet.pair (num t) (f t) ∈ e F :=
    ef.symm ▸ ZFSet.mem_range.mpr ⟨t,rfl⟩
  obtain ⟨x,hx⟩ := r.down hp
  have hq : ({num t,f t} : ZFSet.{0}) ∈ e x := by
    rw [hx,ZFSet.pair]
    exact mem_pair.mpr (.inr rfl)
  obtain ⟨q,eq⟩ := r.down hq
  apply r.down (A := q)
  rw [eq]
  exact mem_pair.mpr (.inr rfl)

private theorem make_addresses (en : e A = N) (ec : e C = palette)
    (ef : e F = ZFSet.range (fun n => ZFSet.pair (num n) (address n))) :
    Iterates s A (Ray.AddressStep s C) F := by
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    have h := r.mem.mp hz
    rw [ef,mem_range] at h
    obtain ⟨t,ht⟩ := h
    obtain ⟨i,ei⟩ := r.nat_image t
    obtain ⟨D,ed⟩ := table_entry r ef t
    exact ⟨i,D,r.standard_num.mpr ⟨_,ei⟩,r.inj (by rw [r.pair,ei,ed,ht])⟩
  · intro i ni
    obtain ⟨t,ei⟩ := r.standard_num.mp ni
    obtain ⟨D,ed⟩ := table_entry r ef t
    exact ⟨D,fun Y => (table r ef ei).trans (by rw [← ed,r.inj.eq_iff])⟩
  · intro Y
    rw [table r ef (r.zero.trans num_zero.symm),address,← en,r.inj.eq_iff]
  · intro i j D Y ni hij g
    obtain ⟨t,ei⟩ := r.standard_num.mp ni
    have ej : e j = num (t+1) := by rw [r.succ.mp hij,ei,num_next]
    exact (table r ef ej).trans (reads_step r ec ei ((table r ef ei).mp g)).symm

private theorem make_slices (en : e A = N) (ec : e C = palette)
    (it : Iterates s A (Ray.AddressStep s C) F)
    (es : e S = ZFSet.range (fun n => ZFSet.pair (num n) (slice n))) :
    Ray.SliceGraph s A C F S := by
  intro z
  rw [r.mem,es,mem_range]
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨i,ei⟩ := r.nat_image t
    obtain ⟨X,ex⟩ := table_entry r es t
    exact ⟨i,r.mem.mpr (by rw [ei,en]; exact num_mem _),X,
      r.inj (by rw [r.pair,ei,ex,ht]),(reads_spec r (reads_time r en ec it ei)).mpr ex⟩
  · rintro ⟨i,hi,X,rfl,hx⟩
    obtain ⟨t,ei⟩ := omega_cases (en ▸ r.mem.mp hi : e i ∈ N)
    have ex := (reads_spec r (reads_time r en ec it ei)).mp hx
    exact ⟨t,by rw [r.pair,ei,ex]⟩

omit r in
private theorem make_edges (W : World) : ∃ E, Ray.Edges structureOn W E := by
  let P := fun z : ZFSet.{0} => ∃ x y, structureOn.mem x W ∧ structureOn.mem y W ∧
    (Ray.Later structureOn x y ∨ Ray.Later structureOn y x) ∧ z = ZFSet.pair (val x) (val y)
  let U := ZFSet.prod (val W) (val W)
  have hu : U ∈ universeSet := prod_in Concrete.limit (val_mem W) (val_mem W)
  have hs : ZFSet.sep P U ⊆ U := fun _ h => (mem_sep.mp h).1
  let E := rep _ (mem_vonNeumann_of_subset hs hu)
  have he : val E = ZFSet.sep P U := read _ _
  refine ⟨E,fun z => ?_⟩
  rw [realization.mem,he,mem_sep]
  constructor
  · rintro ⟨_,x,y,hx,hy,p,eq⟩
    exact ⟨x,y,hx,hy,p,realization.inj (eq.trans (realization.pair x y).symm)⟩
  · rintro ⟨x,y,hx,hy,p,rfl⟩
    rw [realization.pair]
    exact ⟨pair_mem_prod.mpr ⟨hx,hy⟩,x,y,hx,hy,p,rfl⟩

omit r in
theorem concrete_built :
    ∃ A B C F S W E, Ray.Built structureOn A B C F S W E := by
  let A := atBlock 0 (by decide)
  let B := rep _ (iteration_mem (X := N) (cap 1 (by decide)))
  let C := rep _ palette_mem
  let W := rep _ carrier_mem
  let F := rep _ addrGraph_mem
  let S := rep _ sliceGraph_mem
  have en : val A = N := readBlock 0 _
  have hn := realization.omega_iff.mpr en
  have it : Iterates structureOn A (Ray.PowerStep structureOn) B := by
    apply realization.iteration (B := atBlock 1 (by decide))
    · rw [readBlock,en]; rfl
    · rw [en]; exact read _ _
  have ec : val C = palette := read _ _
  have hc := (reads_palette realization hn it).mpr ec
  have ai := make_addresses realization en ec (F := F) (read _ _)
  have hs := make_slices realization en ec ai (S := S) (read _ _)
  have hw := (reads_vertices realization en ec ai (W := W)).mpr (read _ _)
  obtain ⟨E,he⟩ := make_edges W
  exact ⟨A,B,C,F,S,W,E,hn,it,hc,ai,hs,hw,he,addr_spec realization en ec ai⟩

end ZF.TypeCardinal
