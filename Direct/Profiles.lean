import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Max

/-!
# Complement enumerations and layer offsets

A cofinite tier list is represented by the *omitted* labels. Here `p I l`
is the last selected position at or below ray `l` for a good omission set.
All the arithmetic of restoring the first gap is quantified over arbitrary
finite omission sets. No bound on the number of tiers is used.
-/

namespace Direct.Profile

abbrev Omit := Finset ℕ
def Good (I : Omit) : Prop := ∀ a ∈ I, 2 ≤ a
def p (I : Omit) (l : ℕ) : ℕ := l - (I.filter (· ≤ l)).card
def gap (i j : ℕ) : Omit := Finset.Ioo i j

variable {I J K : Omit} {i j l t : ℕ}

@[simp] theorem mem_gap : l ∈ gap i j ↔ i < l ∧ l < j :=
  Finset.mem_Ioo

@[simp] theorem good_empty : Good ∅ := by
  intro a ha
  exact (Finset.notMem_empty a ha).elim

theorem good_gap (hi : 1 ≤ i) (j : ℕ) : Good (gap i j) := by
  intro a ha
  obtain ⟨_,_⟩ := mem_gap.mp ha
  omega

theorem good_tail (hi : 1 ≤ i) (hj : i < j) (hK : ∀ a ∈ K, j < a) : Good K := by
  intro a ha
  have := hK a ha
  omega

theorem Good.union (hI : Good I) (hJ : Good J) : Good (I ∪ J) := by
  intro a ha
  exact (Finset.mem_union.mp ha).elim (hI a) (hJ a)

@[simp] theorem p_empty (l : ℕ) : p ∅ l = l := by simp [p]
theorem p_le (I : Omit) (l : ℕ) : p I l ≤ l := Nat.sub_le _ _

theorem p_eq (h : ∀ a ∈ I, l < a) : p I l = l := by
  have he : I.filter (· ≤ l) = ∅ := Finset.filter_eq_empty_iff.mpr fun a ha =>
    not_le.mpr (h a ha)
  simp only [p, he, Finset.card_empty, Nat.sub_zero]

theorem p_anti (h : I ⊆ J) (l : ℕ) : p J l ≤ p I l := by
  apply Nat.sub_le_sub_left
  apply Finset.card_le_card
  intro x hx
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨h h₁,h₂⟩

theorem p_skip (h : l+1 ∈ I) : p I (l+1) = p I l := by
  have he : I.filter (· ≤ l+1) = insert (l+1) (I.filter (· ≤ l)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    by_cases hx : x = l+1
    · subst x
      simp [h]
    · constructor
      · intro u
        exact Or.inr ⟨u.1, by omega⟩
      · intro u
        exact ⟨(u.resolve_left hx).1, by omega⟩
  have hn : l+1 ∉ I.filter (· ≤ l) := fun a => by
    have := (Finset.mem_filter.mp a).2
    omega
  unfold p
  rw [he, Finset.card_insert_of_notMem hn]
  omega

private theorem filter_step (h : l+1 ∉ I) :
    I.filter (· ≤ l+1) = I.filter (· ≤ l) := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · intro u
    have hx : x ≠ l+1 := by rintro rfl; exact h u.1
    exact ⟨u.1, by omega⟩
  · intro u
    exact ⟨u.1, by omega⟩

theorem p_mono (I : Omit) : Monotone (p I) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases h : n+1 ∈ I
  · exact (p_skip h).ge
  unfold p
  rw [filter_step h]
  omega

theorem p_step_le (I : Omit) (l : ℕ) : p I (l+1) ≤ p I l + 1 := by
  by_cases h : l+1 ∈ I
  · rw [p_skip h]; omega
  unfold p
  rw [filter_step h]
  omega

theorem p_step (hI : Good I) (h : l+1 ∉ I) : p I (l+1) = p I l + 1 := by
  have sub : I.filter (· ≤ l) ⊆ Finset.Ioc 0 l := by
    intro a ha
    obtain ⟨ha,hl⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le (by decide : 0 < 2) (hI a ha),hl⟩
  have hle := Finset.card_le_card sub
  rw [Nat.card_Ioc] at hle
  unfold p
  rw [filter_step h]
  omega

private theorem reachable (I : Omit) (t : ℕ) : ∃ l, t ≤ p I l := by
  refine ⟨t + I.card, ?_⟩
  have := Finset.card_filter_le I (· ≤ t + I.card)
  unfold p
  omega

/-- The increasing enumeration of the selected labels for a good omission set. -/
noncomputable def seq (I : Omit) (t : ℕ) := Nat.find (reachable I t)

theorem p_lt_iff (I : Omit) (l t : ℕ) : p I l < t ↔ l < seq I t := by
  constructor
  · intro h
    exact (Nat.lt_find_iff (reachable I t) l).mpr fun x hx =>
      not_le.mpr (lt_of_le_of_lt (p_mono I hx) h)
  · intro h
    exact lt_of_not_ge (Nat.find_min (reachable I t) h)

theorem p_seq (I : Omit) (t : ℕ) : p I (seq I t) = t := by
  have low : t ≤ p I (seq I t) := Nat.find_spec (reachable I t)
  generalize hs : seq I t = a at low ⊢
  cases a with
  | zero => have := p_le I 0; omega
  | succ a =>
    have prev : p I a < t := (p_lt_iff I a t).mpr (by omega)
    have := p_step_le I a
    omega

theorem strict (I : Omit) : StrictMono (seq I) := by
  intro a b hab
  rw [← p_lt_iff, p_seq]
  exact hab

theorem le_seq (I : Omit) (t : ℕ) : t ≤ seq I t := by
  simpa only [p_seq] using p_le I (seq I t)

theorem seq_eq (h : ∀ a ∈ I, t < a) : seq I t = t := by
  refine le_antisymm (le_of_not_gt ?_) (le_seq I t)
  intro ht
  have := (p_lt_iff I t t).mpr ht
  rw [p_eq h] at this
  omega

@[simp] theorem seq_empty (t : ℕ) : seq ∅ t = t :=
  seq_eq (by simp)

theorem seq_zero (hI : Good I) : seq I 0 = 0 :=
  seq_eq fun a ha => lt_of_lt_of_le (by decide : 0 < 2) (hI a ha)

theorem seq_one (hI : Good I) : seq I 1 = 1 := seq_eq hI

theorem seq_not_mem (hI : Good I) (t : ℕ) : seq I t ∉ I := by
  intro h
  generalize hs : seq I t = l at h
  cases l with
  | zero => have := hI 0 h; omega
  | succ a =>
    have prev := (p_lt_iff I a t).mpr (by omega)
    have := p_seq I t
    rw [hs, p_skip h] at this
    omega

theorem seq_p (hI : Good I) (hl : l ∉ I) : seq I (p I l) = l := by
  refine le_antisymm (le_of_not_gt ?_) ?_
  · intro h
    have := (p_lt_iff I l (p I l)).mpr h
    omega
  cases l with
  | zero => omega
  | succ l =>
    have hh := (p_lt_iff I l (p I (l+1))).mp (by rw [p_step hI hl]; omega)
    omega

theorem mem_iff (hI : Good I) : (∃ t, seq I t = l) ↔ l ∉ I := by
  constructor
  · rintro ⟨t,rfl⟩
    exact seq_not_mem hI t
  · intro hl
    exact ⟨_, seq_p hI hl⟩

theorem prefix_p (h : ∀ k ≤ t, seq I k = seq J k) (l : ℕ) :
    p I l = p J l ∨ (t ≤ p I l ∧ t ≤ p J l) := by
  have hh : ∀ k ≤ t, p I l < k ↔ p J l < k := by
    intro k hk
    rw [p_lt_iff, p_lt_iff, h k hk]
  have hlast := hh t le_rfl
  by_cases hi : t ≤ p I l
  · exact Or.inr ⟨hi, by omega⟩
  have hx := hh (p I l + 1) (by omega)
  have hy := hh (p J l + 1) (by omega)
  left
  omega


/-- After the first gap is restored, an omitted label in the remainder
is strictly above its upper endpoint. -/
theorem decompose (hI : Good I) (hne : I.Nonempty) :
    ∃ (i j : ℕ) (K : Omit), 1 ≤ i ∧ i+1 < j ∧ (∀ a ∈ K, j < a) ∧
      I = gap i j ∪ K ∧ K.card < I.card := by
  let a := I.min' hne
  have ha : a ∈ I := I.min'_mem hne
  have ha2 := hI a ha
  have ex : ∃ j : ℕ, a < j ∧ j ∉ I := by
    refine ⟨I.max' hne + 1, Nat.lt_succ_of_le (I.le_max' _ ha), ?_⟩
    intro h
    have : I.max' hne + 1 ≤ I.max' hne := I.le_max' _ h
    omega
  let j := Nat.find ex
  have hj : a < j ∧ j ∉ I := Nat.find_spec ex
  let K := I.filter (j < ·)
  refine ⟨a-1, j, K, by omega, by omega, fun _ hx => (Finset.mem_filter.mp hx).2, ?_, ?_⟩
  · ext x
    simp only [K, Finset.mem_union, mem_gap, Finset.mem_filter]
    constructor
    · intro hx
      have : a ≤ x := I.min'_le x hx
      have : x ≠ j := by rintro rfl; exact hj.2 hx
      by_cases h : x < j
      · exact Or.inl ⟨by omega,h⟩
      · exact Or.inr ⟨hx,by omega⟩
    · rintro (⟨hl,hr⟩|hx)
      · by_cases hx : x = a
        · exact hx.symm ▸ ha
        · by_contra h
          exact Nat.find_min ex hr ⟨by omega,h⟩
      · exact hx.1
  · apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨a,ha,?_⟩
    intro h
    have : j < a := (Finset.mem_filter.mp h).2
    omega

theorem seq_before (hK : ∀ a ∈ K, j < a) (hj : i < j) (ht : t ≤ i) :
    seq (gap i j ∪ K) t = t := by
  apply seq_eq
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · have := (mem_gap.mp hx).1
    omega
  · have := hK x hx
    omega

theorem seq_before_gap (ht : t ≤ i) (j : ℕ) : seq (gap i j) t = t := by
  apply seq_eq
  intro x hx
  exact lt_of_le_of_lt ht (mem_gap.mp hx).1

private theorem p_before (hK : ∀ a ∈ K, j < a) (i : ℕ) (hl : l < j) :
    p (gap i j ∪ K) l = p (gap i j) l := by
  have he : K.filter (· ≤ l) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun a ha => not_le.mpr (hl.trans (hK a ha))
  simp only [p, Finset.filter_union, he, Finset.union_empty]

private theorem p_after (hK : ∀ a ∈ K, j < a) (i : ℕ) (hl : j ≤ l) :
    p (gap i j ∪ K) l = p K l - (j-i-1) := by
  have he : (gap i j).filter (· ≤ l) = gap i j :=
    Finset.filter_eq_self.mpr fun a ha => le_trans (mem_gap.mp ha).2.le hl
  have hd : Disjoint (gap i j) (K.filter (· ≤ l)) := by
    apply Finset.disjoint_left.mpr
    intro a ha h
    exact lt_asymm (mem_gap.mp ha).2 (hK a (Finset.mem_filter.mp h).1)
  unfold p
  rw [Finset.filter_union, he, Finset.card_union_of_disjoint hd, gap, Nat.card_Ioo]
  omega

theorem p_gap (i j l : ℕ) : p (gap i j) l =
    if l < j then min l i else l - (j-i-1) := by
  by_cases h : l < j
  · rw [if_pos h]
    have he : (gap i j).filter (· ≤ l) = Finset.Ioc i l := by
      ext x
      simp only [Finset.mem_filter, mem_gap, Finset.mem_Ioc]
      omega
    rw [p, he, Nat.card_Ioc]
    omega
  · rw [if_neg h]
    simpa using p_after (K := ∅) (j := j) (l := l) (by simp) i (not_lt.mp h)

theorem p_tail (hK : ∀ a ∈ K, j < a) (hl : j ≤ l) : j ≤ p K l := by
  have he := p_eq (I := K) (l := j) hK
  exact he ▸ p_mono K hl

theorem seq_shift (hi : 1 ≤ i) (hj : i < j) (hK : ∀ a ∈ K, j < a) (q : ℕ) :
    seq (gap i j ∪ K) (i+1+q) = seq K (j+q) := by
  have hg := good_tail hi hj hK
  have hl : j ≤ seq K (j+q) := by have := le_seq K (j+q); omega
  have hn : seq K (j+q) ∉ gap i j ∪ K := by
    intro ha
    rcases Finset.mem_union.mp ha with ha|ha
    · exact not_lt.mpr hl (mem_gap.mp ha).2
    · exact seq_not_mem hg _ ha
  have hp : p (gap i j ∪ K) (seq K (j+q)) = i+1+q := by
    rw [p_after hK i hl, p_seq]
    omega
  rw [← hp]
  exact seq_p ((good_gap hi j).union hg) hn

theorem seq_first_gap (hi : 1 ≤ i) (hj : i < j) (hK : ∀ a ∈ K, j < a) :
    seq (gap i j ∪ K) (i+1) = j := by
  simpa only [Nat.add_zero, seq_eq hK] using seq_shift hi hj hK 0

theorem seq_gap (hi : 1 ≤ i) (hj : i < j) : seq (gap i j) (i+1) = j := by
  simpa using seq_first_gap hi hj (K := ∅) (by simp)

theorem prefix_gap (hi : 1 ≤ i) (hj : i < j) (hK : ∀ a ∈ K, j < a) :
    ∀ t ≤ i+1, seq (gap i j ∪ K) t = seq (gap i j) t := by
  intro t ht
  by_cases h : t = i+1
  · rw [h, seq_first_gap hi hj hK, seq_gap hi hj]
  rw [seq_before hK hj (show t ≤ i by omega), seq_before_gap (show t ≤ i by omega)]

theorem ball_eq (_hi : 1 ≤ i) (hj : i < j) (hK : ∀ a ∈ K, j < a) (l : ℕ) :
    p (gap i j ∪ K) l - (i+1) = p K l - j := by
  by_cases hl : l < j
  · rw [p_before hK i hl, p_gap, if_pos hl]
    have := p_le K l
    omega
  rw [p_after hK i (not_lt.mp hl)]
  omega

theorem ball_gap_eq (hi : 1 ≤ i) (hj : i < j) (l : ℕ) :
    p (gap i j) l - (i+1) = p ∅ l - j := by
  simpa only [Finset.union_empty] using ball_eq hi hj (K := ∅) (by simp) l

theorem shift_eq (hi : 1 ≤ i) (hj : i < j) (hK : ∀ a ∈ K, j < a) (l : ℕ) :
    p (gap i j) l - p (gap i j ∪ K) l = p ∅ l - p K l := by
  by_cases hl : l < j
  · rw [p_before hK i hl, p_empty, p_eq (I := K) (l := l) (fun a ha => hl.trans (hK a ha))]
    omega
  have := p_tail hK (not_lt.mp hl)
  rw [p_after hK i (not_lt.mp hl), p_empty, p_gap, if_neg hl]
  omega

private theorem p_const {a b : ℕ} (hab : a ≤ b)
    (h : ∀ x, a < x → x ≤ b → x ∈ I) : p I b = p I a := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    rcases lt_or_eq_of_le hab with hl|he
    · rw [p_skip (h (b+1) hl le_rfl)]
      exact ih (by omega) fun x hx hxb => h x hx (by omega)
    · rw [he]

/-- Every required finite selection, except a skipped first link from zero,
is an actual contiguous block of a good cofinite tier sequence. -/
theorem window (s : ℕ → ℕ) (hs : StrictMono s) (h : 0 < s 0 ∨ s 1 = 1) (n : ℕ) :
    ∃ I : Omit, Good I ∧ ∀ k ≤ n, seq I (s 0 + k) = s k := by
  classical
  let I := (Finset.Ioo (s 0) (s n)).filter fun x => ¬ ∃ k, s k = x
  have mem (x : ℕ) : x ∈ I ↔ (s 0 < x ∧ x < s n) ∧ ¬ ∃ k, s k = x := by
    simp only [I, Finset.mem_filter, Finset.mem_Ioo]
  have hg : Good I := by
    intro x hx
    obtain ⟨⟨hl,_⟩,hn⟩ := (mem x).mp hx
    have h1 : s 1 ≠ x := fun he => hn ⟨1,he⟩
    omega
  have keep (k : ℕ) : s k ∉ I :=
    fun hx => ((mem _).mp hx).2 ⟨k,rfl⟩
  have hp : ∀ k ≤ n, p I (s k) = s 0 + k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact p_eq fun x hx => ((mem x).mp hx).1.1
    | succ k ih =>
      intro hkn
      have hlt : s k < s (k+1) := hs (Nat.lt_succ_self k)
      have hle := hs.monotone hkn
      have skipped : ∀ x, s k < x → x ≤ s (k+1)-1 → x ∈ I := by
        intro x hx hx'
        have h0 := hs.monotone (Nat.zero_le k)
        refine (mem x).mpr ⟨⟨by omega, by omega⟩, ?_⟩
        rintro ⟨i,rfl⟩
        by_cases hki : i ≤ k
        · exact (not_lt.mpr (hs.monotone hki)) hx
        have := hs.monotone (show k+1 ≤ i by omega)
        omega
      have step : s (k+1)-1+1 = s (k+1) := by omega
      have hh := p_step hg (l := s (k+1)-1) (by rw [step]; exact keep _)
      rw [step, p_const (a := s k) (b := s (k+1)-1) (by omega) skipped, ih (by omega)] at hh
      omega
  refine ⟨I,hg,fun k hk => ?_⟩
  rw [← hp k hk, seq_p hg (keep k)]

end Direct.Profile
