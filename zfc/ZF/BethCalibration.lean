import ZF.BethCardinal
import ZF.BethBase

/-!
# Reading the internal powerset formulas in actual sets

An interpretation here is an injective copy of a transitive family of
sets which contains ω and all subsets of each of its members. These
hypotheses hold for a suitable bounded von Neumann level, as shown in
the companion example. They would be unjustified for arbitrary models
of first-order ZFC. No such hypothesis enters the object proofs.
-/
noncomputable section
namespace ZF.BethCalibration
open Stage Cardinal Ordinal ZFSet
variable {M : Type} {s : Str M} {e : M → ZFSet.{0}}

/-- The membership structure is transitive and full for subsets, with
the actual empty set and Kuratowski pair. It contains ω. -/
structure Realizes (s : Str M) (e : M → ZFSet.{0}) : Prop where
  inj : Function.Injective e
  mem : ∀ {x y}, s.mem x y ↔ e x ∈ e y
  zero : e s.zero = ∅
  pair : ∀ x y, e (s.pair x y) = ZFSet.pair (e x) (e y)
  down : ∀ {A : M} {y : ZFSet.{0}}, y ∈ e A → ∃ x, e x = y
  full : ∀ {A : M} {Y : ZFSet.{0}}, Y ⊆ e A → ∃ X, e X = Y
  omega : ∃ N, e N = (ω : Ordinal.{0}).toZFSet

def num (n : ℕ) := (n : Ordinal.{0}).toZFSet

theorem num_zero : num 0 = ∅ := by simp [num]

theorem num_next (n : ℕ) : num (n+1) = insert (num n) (num n) := by
  rw [num,num,Nat.cast_add_one,toZFSet_add_one]

theorem num_mem (n : ℕ) : num n ∈ (ω : Ordinal.{0}).toZFSet :=
  toZFSet_mem_toZFSet_iff.mpr (natCast_lt_omega0 n)

theorem omega_cases {x : ZFSet.{0}} (h : x ∈ (ω : Ordinal.{0}).toZFSet) :
    ∃ n : ℕ, x = num n := by
  obtain ⟨a,ha,rfl⟩ := mem_toZFSet_iff.mp h
  obtain ⟨n,rfl⟩ := lt_omega0.mp ha
  exact ⟨n,rfl⟩

namespace Realizes
variable (r : Realizes s e)
variable {i j X Y A B C D L N F x : M}
include r

theorem nat_image (n : ℕ) : ∃ i, e i = num n := by
  obtain ⟨N,en⟩ := r.omega
  exact r.down (A := N) (en.symm ▸ num_mem n)

theorem succ : Succ s i j ↔ e j = insert (e i) (e i) := by
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [mem_insert_iff]
    constructor
    · intro hz
      obtain ⟨a,rfl⟩ := r.down hz
      exact ((h _).mp (r.mem.mpr hz)).elim (fun t => .inr (r.mem.mp t))
        (fun eq => .inl (congrArg _ eq))
    · rintro (rfl|hz)
      · exact r.mem.mp (succMem h)
      · obtain ⟨a,rfl⟩ := r.down hz
        exact r.mem.mp ((h _).mpr (.inl (r.mem.mpr hz)))
  · intro eq z
    rw [r.mem,eq,mem_insert_iff,r.mem,r.inj.eq_iff,or_comm]

theorem standard_num : Num s i ↔ ∃ n, e i = num n := by
  constructor
  · intro hi
    obtain ⟨N,en⟩ := r.omega
    have ind : Ind s N := by
      refine ⟨r.mem.mpr ?_,fun j hj => ?_⟩
      · rw [en,r.zero,← num_zero]
        exact num_mem 0
      · have tj := r.mem.mp hj
        rw [en] at tj
        obtain ⟨n,ej⟩ := omega_cases tj
        obtain ⟨k,ek⟩ := r.nat_image (n+1)
        refine ⟨k,r.mem.mpr ?_,r.succ.mpr ?_⟩
        · rw [ek,en]
          exact num_mem _
        · rw [ek,ej,num_next]
    have ei := r.mem.mp (hi N ind)
    rw [en] at ei
    exact omega_cases ei
  · rintro ⟨n,ei⟩
    intro A ind
    induction n generalizing i with
    | zero =>
      have eq := r.inj (ei.trans (num_zero.trans r.zero.symm))
      exact eq.symm ▸ ind.1
    | succ n ih =>
      obtain ⟨j,ej⟩ := r.nat_image n
      obtain ⟨k,hk,sk⟩ := ind.2 j (ih ej)
      have ek := r.succ.mp sk
      rw [ej,← num_next] at ek
      exact r.inj (ek.trans ei.symm) ▸ hk

theorem omega_iff : Ray.Omega s N ↔ e N = (ω : Ordinal.{0}).toZFSet := by
  constructor
  · intro hn
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨i,rfl⟩ := r.down hz
      obtain ⟨n,ei⟩ := r.standard_num.mp ((hn _).mp (r.mem.mpr hz))
      exact ei.symm ▸ num_mem n
    · intro hz
      obtain ⟨n,rfl⟩ := omega_cases hz
      obtain ⟨i,ei⟩ := r.nat_image n
      exact ei ▸ r.mem.mp ((hn _).mpr (r.standard_num.mpr ⟨n,ei⟩))
  · intro en i
    rw [r.mem,en,r.standard_num]
    exact ⟨omega_cases,fun ⟨n,ei⟩ => ei.symm ▸ num_mem n⟩

theorem sub_iff : Ray.Sub s X Y ↔ e X ⊆ e Y := by
  constructor
  · intro sub z hz
    obtain ⟨x,rfl⟩ := r.down hz
    exact r.mem.mp (sub x (r.mem.mpr hz))
  · exact fun sub _ hz => r.mem.mpr (sub (r.mem.mp hz))

theorem power_iff : Ray.PowerStep s i X Y ↔ e Y = powerset (e X) := by
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [mem_powerset]
    constructor
    · intro hz
      obtain ⟨a,rfl⟩ := r.down hz
      exact r.sub_iff.mp ((h _).mp (r.mem.mpr hz))
    · intro sub
      obtain ⟨a,rfl⟩ := r.full sub
      exact r.mem.mp ((h _).mpr (r.sub_iff.mpr sub))
  · intro eq z
    rw [r.mem,eq,mem_powerset,r.sub_iff]

theorem reads_stage (it : Iterates s A (Ray.PowerStep s) F) {n : ℕ} (ei : e i = num n) :
    Graph s F i X ↔ e X = BethCardinal.stage (e A) n := by
  induction n generalizing i X with
  | zero =>
    have eq := r.inj (ei.trans (num_zero.trans r.zero.symm))
    subst i
    rw [it.2.2.1,BethCardinal.stage,r.inj.eq_iff]
  | succ n ih =>
    obtain ⟨j,ej⟩ := r.nat_image n
    have nj := r.standard_num.mpr ⟨n,ej⟩
    have sj : Succ s j i := r.succ.mpr (by rw [ei,ej,num_next])
    obtain ⟨Y,hy⟩ := it.2.1 _ nj
    have ey := (hy _).mpr rfl
    rw [it.2.2.2 _ _ _ _ nj sj ey,r.power_iff,(ih ej).mp ey,BethCardinal.stage]

theorem reads_block (b : Beth.Block s A B) : e B = BethCardinal.block (e A) := by
  obtain ⟨F,it,hB⟩ := b
  apply ZFSet.ext
  intro z
  rw [BethCardinal.block,ZFSet.mem_iUnion]
  constructor
  · intro hz
    obtain ⟨x,rfl⟩ := r.down hz
    obtain ⟨i,X,ni,ix,hx⟩ := (hB _).mp (r.mem.mpr hz)
    obtain ⟨n,ei⟩ := r.standard_num.mp ni
    exact ⟨n,(r.reads_stage it ei).mp ix ▸ r.mem.mp hx⟩
  · rintro ⟨n,hn⟩
    obtain ⟨i,ei⟩ := r.nat_image n
    have ni := r.standard_num.mpr ⟨n,ei⟩
    obtain ⟨X,hX⟩ := it.2.1 i ni
    have ix := (hX _).mpr rfl
    rw [← (r.reads_stage it ei).mp ix] at hn
    obtain ⟨x,rfl⟩ := r.down hn
    exact r.mem.mp ((hB _).mpr ⟨i,X,ni,ix,r.mem.mpr hn⟩)

theorem reads_four (data : Beth.Four s N B C D L) :
    e N = BethCardinal.blocks 0 ∧ e B = BethCardinal.blocks 1 ∧
    e C = BethCardinal.blocks 2 ∧ e D = BethCardinal.blocks 3 ∧
    e L = BethCardinal.blocks 4 := by
  obtain ⟨hn,hb,hc,hd,hl⟩ := data
  have en : e N = BethCardinal.blocks 0 := r.omega_iff.mp hn
  have eb : e B = BethCardinal.blocks 1 := (r.reads_block hb).trans (congrArg _ en)
  have ec : e C = BethCardinal.blocks 2 := (r.reads_block hc).trans (congrArg _ eb)
  have ed : e D = BethCardinal.blocks 3 := (r.reads_block hd).trans (congrArg _ ec)
  have el : e L = BethCardinal.blocks 4 := (r.reads_block hl).trans (congrArg _ ed)
  exact ⟨en,eb,ec,ed,el⟩

theorem tr (ta : Tr s A) : (e A).IsTransitive := by
  intro x hx y hy
  obtain ⟨a,rfl⟩ := r.down hx
  obtain ⟨b,rfl⟩ := r.down hy
  exact r.mem.mp (ta _ _ (r.mem.mpr hx) (r.mem.mpr hy))

theorem card_embedding {f : M}
    (tot : ∀ a, s.mem a A → ∃ b, s.mem b Y ∧ Graph s f a b)
    (inj : ∀ a b u v, s.mem a A → s.mem b A → s.mem u Y → s.mem v Y →
      Graph s f a u → Graph s f b v → (a = b ↔ u = v)) :
    (e A).card ≤ (e Y).card := by
  have pick (a : e A) : ∃ x y, e x = a.val ∧ s.mem x A ∧ s.mem y Y ∧ Graph s f x y := by
    obtain ⟨x,hx⟩ := r.down a.property
    have xa := r.mem.mpr (show e x ∈ e A from hx.symm ▸ a.property)
    obtain ⟨y,hy,g⟩ := tot _ xa
    exact ⟨x,y,hx,xa,hy,g⟩
  choose X Y' ex xa ye gg using pick
  let F : e A → e Y := fun a => ⟨e (Y' a),r.mem.mp (ye a)⟩
  have fi : Function.Injective F := by
    intro a b eq
    have yb : Y' a = Y' b := r.inj (congrArg Subtype.val eq)
    have xb := (inj _ _ _ _ (xa a) (xa b) (ye a) (ye b) (gg a) (gg b)).mpr yb
    exact Subtype.ext ((ex a).symm.trans ((congrArg e xb).trans (ex b)))
  rw [← Cardinal.lift_le.{1},← ZFSet.cardinalMk_coe_sort,← ZFSet.cardinalMk_coe_sort]
  exact Cardinal.mk_le_of_injective fi

/-- The hereditary predicate also bounds objects outside the final block.
Only the transitive envelope must embed in some finite stage. -/
theorem reads_hereditary (data : Beth.Four s N B C D L) (hx : Beth.Hereditary s D x) :
    (BethCardinal.hull (e x)).card < beth (ω * 4) := by
  obtain ⟨F,i,Y,A,it,ni,iy,ta,xa,f,tot,inj⟩ := hx
  obtain ⟨n,ei⟩ := r.standard_num.mp ni
  have ed := (r.reads_four data).2.2.2.1
  have ey := (r.reads_stage it ei).mp iy
  have sm := card_mono ((BethCardinal.hull_least _).2.2 _ (r.tr ta) (r.mem.mp xa))
  apply (sm.trans (r.card_embedding tot inj)).trans_lt
  rw [ey,ed,BethCardinal.finite_stage_card,beth_lt_beth]
  change ω * ((3 : ℕ) : Ordinal.{0}) + n < ω * (((3 : ℕ) + 1 : ℕ) : Ordinal.{0})
  rw [Nat.cast_add_one 3,mul_add,mul_one]
  exact add_lt_add_right (natCast_lt_omega0 n) _

theorem calibration (data : Beth.Four s N B C D L) :
    e L = BethCardinal.blocks 4 ∧ (e L).card = beth (ω * 4) ∧
    ∀ x, Beth.Hereditary s D x → (BethCardinal.hull (e x)).card < beth (ω * 4) := by
  have eq := (r.reads_four data).2.2.2.2
  exact ⟨eq,eq.symm ▸ BethCardinal.four.1,fun _ => r.reads_hereditary data⟩

end Realizes
end ZF.BethCalibration
