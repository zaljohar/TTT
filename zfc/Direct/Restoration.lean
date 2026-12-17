import Direct.Lifts
import Direct.Profiles

/-!
# Restoration of the first missing block

Fix all membership links of an atlas before selecting any tiers. An induction
on the number of missing labels constructs the simultaneous coordinate
changes for the whole cofinite selection. At a shared endpoint of two gaps,
the very same change of coordinates is used by the two incident edges.
-/

noncomputable section
namespace Direct.Atlas
open Profile

variable {G W : Type} [Group G] [MulAction G W] (A : Atlas G W)
  {i j : ℕ} {I K : Omit}

theorem adjacent (i : ℕ) (x y : W) :
    A.E i (i+1) x y ↔ (A.C ∅).rel i x y := by
  by_cases hi : i = 0 <;> simp [E, hi]

private theorem uninterrupted {n : ℕ} (h : ∀ a ∈ I, n < a) : Common I ∅ n := by
  intro k hk
  rw [seq_eq (I := I) (t := k) (fun a ha => lt_of_le_of_lt hk (h a ha)), seq_empty]

/-- The extra prefix normalization enables the next restoration. -/
def Realizes (I : Omit) : Prop :=
  ∃ θ : ℕ → Equiv.Perm W,
    (∀ t, (∀ a ∈ I, t < a) → θ t = A.π I ∅ t) ∧
    ∀ t x y, A.E (seq I t) (seq I (t+1)) (θ t x) (θ (t+1) y) ↔ (A.C I).rel t x y

private theorem complete : A.Realizes ∅ := by
  refine ⟨A.π ∅ ∅, fun _ _ => rfl, ?_⟩
  intro t x y
  rw [seq_empty, seq_empty, adjacent, A.self _ good_empty, A.self _ good_empty]

private theorem restore (hi : 1 ≤ i) (hj : i+1 < j) (hK : ∀ a ∈ K, j < a)
    (H : A.Realizes K) : A.Realizes (gap i j ∪ K) := by
  let I := gap i j ∪ K
  let D := gap i j
  have hij : i < j := by omega
  have hD : Good D := good_gap hi j
  have hI : Good I := hD.union (good_tail hi hij hK)
  have hID : Common I D (i+1) := prefix_gap hi hij hK
  have hD0 : Common D ∅ i := by
    apply uninterrupted
    intro a ha
    exact (mem_gap.mp ha).1
  have hI0 : Common I ∅ i := by
    intro t ht
    exact (hID t (by omega)).trans (hD0 t ht)
  have hDI : D ⊆ I := Finset.subset_union_left
  obtain ⟨φ,hφ0,hφ⟩ := H
  obtain ⟨e,he0,he⟩ := (A.transport i j K hi hj hK).lifts
  let θ : ℕ → Equiv.Perm W := fun t =>
    if t ≤ i then A.π I ∅ t else (e (t-(i+1))).trans (φ (j+(t-(i+1))))
  have low (t : ℕ) (ht : t ≤ i) : θ t = A.π I ∅ t := if_pos ht
  have high (q : ℕ) : θ (i+1+q) = (e q).trans (φ (j+q)) := by
    dsimp only [θ]
    rw [if_neg (show ¬i+1+q ≤ i by omega), Nat.add_sub_cancel_left]
  refine ⟨θ, ?_, ?_⟩
  · intro t ht
    have hm : i+1 ∈ I := Finset.mem_union.mpr (Or.inl (mem_gap.mpr ⟨by omega, hj⟩))
    exact low t (Nat.le_of_lt_succ (ht _ hm))
  intro t x y
  change A.E (seq I t) (seq I (t+1)) _ _ ↔ (A.C I).rel t x y
  rcases lt_trichotomy t i with ht|ht|ht
  · have hh : Common I ∅ (t+1) := fun k hk => hI0 k (by omega)
    rw [hh t (by omega), hh (t+1) le_rfl, seq_empty, seq_empty, adjacent,
      low t (by omega), low (t+1) (by omega)]
    exact A.link _ _ t hI good_empty (Finset.empty_subset _) hh x y
  · subst t
    have lower : (A.π D ∅ i).symm (A.π I ∅ i x) = A.π I D i x := by
      have hh : Common I D i := fun k hk => hID k (by omega)
      rw [← A.compose I D ∅ i hI hD good_empty hDI (Finset.empty_subset _) hh hD0 x,
        Equiv.symm_apply_apply]
    have upper : (A.α i j).symm (θ (i+1) y) = A.π I D (i+1) y := by
      rw [show θ (i+1) = (e 0).trans (φ j) from high 0,
        Equiv.trans_apply, hφ0 j hK, he0, Equiv.trans_apply, Equiv.trans_apply,
        Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    have hsel : seq I (i+1) = j := seq_first_gap hi hij hK
    rw [hI0 i le_rfl, seq_empty, hsel, low i le_rfl, E,
      if_neg (by omega : i ≠ 0), if_neg (by omega : j ≠ i+1), lower, upper]
    exact A.link I D i hI hD hDI hID x y
  · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le ht
    have hl (r : ℕ) : seq I (i+1+r) = seq K (j+r) := seq_shift hi hij hK r
    rw [Nat.add_assoc (i+1) q 1, hl q, hl (q+1), high q, high (q+1),
      Equiv.trans_apply, Equiv.trans_apply, ← Nat.add_assoc j q 1,
      hφ (j+q), he q]

/-- Simultaneous isomorphism of every good cofinite selection to its chain. -/
theorem realizes {I : Omit} (hI : Good I) : A.Realizes I := by
  by_cases h : I.Nonempty
  · obtain ⟨i,j,K,hi,hj,hK,he,hlt⟩ := decompose hI h
    have hgood := good_tail hi (show i < j by omega) hK
    have hrec := realizes hgood
    rw [he]
    exact A.restore hi hj hK hrec
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact A.complete
termination_by I.card

private theorem usualStart (s : ℕ → ℕ) (hs : StrictMono s) (h : 0 < s 0 ∨ s 1 = 1)
    (n : ℕ) :
    ∃ (C : Chain G W) (k : ℕ) (θ : ℕ → Equiv.Perm W),
      ∀ t < n, ∀ x y, A.E (s t) (s (t+1)) (θ t x) (θ (t+1) y) ↔ C.rel (k+t) x y := by
  obtain ⟨I,hI,hsel⟩ := window s hs h n
  obtain ⟨θ,_,hθ⟩ := A.realizes hI
  refine ⟨A.C I,s 0,fun t => θ (s 0+t),?_⟩
  intro t ht x y
  simpa only [Nat.add_assoc, hsel t ht.le, hsel (t+1) ht] using hθ (s 0+t) x y

/-- In the common carrier coordinates, skipping out of zero uses the
immediately preceding tier of the upper endpoint. -/
theorem windows : Windows G A.E := by
  intro s hs n
  by_cases h : 0 < s 0 ∨ s 1 = 1
  · exact A.usualStart s hs h n
  have h01 : s 0 < s 1 := hs (by decide)
  have hz : s 0 = 0 := by omega
  let r : ℕ → ℕ := fun t => if t = 0 then s 1-1 else s t
  have hr0 : r 0 = s 1-1 := if_pos rfl
  have hr (t : ℕ) : r (t+1) = s (t+1) := if_neg (by omega)
  have hmono : StrictMono r := by
    apply strictMono_nat_of_lt_succ
    intro t
    rw [hr]
    cases t with
    | zero => change r 0 < s 1; rw [hr0]; omega
    | succ t =>
      rw [hr]
      exact hs (by omega)
  obtain ⟨C,k,θ,hθ⟩ := A.usualStart r hmono (Or.inl (by rw [hr0]; omega)) n
  refine ⟨C,k,θ,?_⟩
  intro t ht x y
  have hh := hθ t ht x y
  rw [hr] at hh
  cases t with
  | zero =>
    rw [hr0] at hh
    have eq : ∀ x y, A.E (s 1-1) (s 1) x y ↔ (A.C ∅).rel (s 1-1) x y := by
      intro a b
      simpa only [show s 1-1+1 = s 1 by omega] using A.adjacent (s 1-1) a b
    rw [eq] at hh
    rw [hz,E,if_pos rfl]
    exact hh
  | succ t =>
    rw [hr] at hh
    exact hh

end Direct.Atlas
