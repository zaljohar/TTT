import Direct.Model
import Direct.Diagnostics

/-! Independent tests of the delivered graph route. The positive and negative
cases use the *same* concrete realRays object throughout. -/

noncomputable section
namespace GraphReview
open Direct Direct.Profile Direct.Locality Direct.OrbitTheory Cardinal

abbrev R := Direct.realRays
abbrev W := R.W
abbrev E := R.membership
abbrev A := R.charts.atlas

/-- The page 12 example. K omits 5, I omits 3 and 5. -/
def K : Omit := {5}
def I : Omit := gap 2 4 ∪ K
def d (l : ℕ) := p ∅ l - p K l

lemma d5 : d 5 = 1 := by decide
lemma k5 : p K 5 = 4 := by decide

/-- The two translations are equal on every ray. Reversing one
subtraction fails already on ray 5. -/
theorem sign_test :
    (∀ l, p (gap 2 4) l - p I l = d l) ∧
    (∀ l, p I l - 3 = p K l - 4) ∧
    (p I 5 - p (gap 2 4) 5 ≠ d 5) := by
  have h : ∀ a ∈ K, 4 < a := by simp [K]
  exact ⟨shift_eq (by decide : 1 ≤ 2) (by decide : 2 < 4) h,
    ball_eq (by decide : 1 ≤ 2) (by decide : 2 < 4) h, by decide⟩

/-- Actual split level 0 of ray 5 in the realized graph. -/
theorem split :
    ∃ x y : W, x ∈ R.ball K 4 ∧ R.move d x ∈ R.ball ∅ 4 ∧
      (∃ h : R.G, h • R.move d x = R.move d y) ∧
      ¬ ∃ g : R.G, g • x = y := by
  let a : R.C := (Sum.inl (5, 0) : Realization.Palette)
  let b : R.C := (Sum.inr ⟨⟨5,by decide⟩, (∅ : Set (Direct.B 4))⟩ : Realization.Palette)
  have ha : R.ray a = 5 := rfl
  have hb : R.ray b = 5 := rfl
  have ea : R.lev a = 0 := rfl
  have eb : R.lev b = 0 := rfl
  have ne : a ≠ b := by
    change (Sum.inl _ : Realization.Palette) ≠ Sum.inr _
    simp
  obtain ⟨x,_,hx,_⟩ := R.laws.fresh ∅ Set.finite_empty a (fun _ => False)
  obtain ⟨y,_,hy,_⟩ := R.laws.fresh ∅ Set.finite_empty b (fun _ => False)
  refine ⟨x,y,?_,?_,?_,?_⟩
  · change p K (R.ray (R.colour x)) - 4 ≤ R.lev (R.colour x)
    rw [hx,ha,ea,k5]
  · change p ∅ (R.ray (R.colour (R.move d x))) - 4 ≤ R.lev (R.colour (R.move d x))
    rw [R.move_ray, R.move_lev, hx, ha, ea, d5, p_empty]
  · apply (colour_eq_orbit R.laws).mp
    apply R.pos
    · rw [R.move_ray,R.move_ray,hx,hy,ha,hb]
    · rw [R.move_lev,R.move_lev,hx,hy,ha,hb,ea,eb]
    · rw [R.move_lev,hx,ha,ea,d5]
      decide
  · intro hg
    exact ne (hx.symm.trans (((colour_eq_orbit R.laws).mpr hg).trans hy))

/-- The comparison requires only a one-way extension.
Interior tests cannot be silently enlarged to include the boundary. -/
theorem boundary_test :
    Forward R.G (R.ball K 4) (R.move d) ∧
    Joint R.G (R.ball K 3) (R.ball K 4) (R.move d) ∧
    ¬ Forward R.G (R.ball ∅ 4) (R.undo d) ∧
    ¬ Joint R.G (R.ball K 4) (R.ball K 4) (R.move d) := by
  obtain ⟨x,y,hx,mx,⟨h,hh⟩,bad⟩ := split
  refine ⟨R.forward _ _, ?_, ?_, ?_⟩
  · apply R.joint (p K) d 3
    intro l hl
    by_cases hl5 : l < 5
    · have e : p K l = l := p_eq (by simpa [K] using hl5)
      simp [d,e] at hl
    · exact k5.ge.trans (p_mono K (Nat.le_of_not_gt hl5))
  · intro wrong
    obtain ⟨g,hg⟩ := wrong _ (Set.finite_singleton _) (Set.singleton_subset_iff.mpr mx) h
    have e := hg _ (Set.mem_singleton _)
    rw [hh,R.undo_move,R.undo_move] at e
    exact bad ⟨g,e⟩
  · intro wrong
    obtain ⟨g,_,hg⟩ := wrong ∅ _ Set.finite_empty (Set.empty_subset _) (Set.finite_singleton _)
      (Set.singleton_subset_iff.mpr hx) 1 h (by simp)
    have e := hg _ (Set.mem_singleton _)
    rw [hh] at e
    exact bad ⟨g,R.move_inj d e.symm⟩

/-- An equivariant injection must induce an injection on orbits. -/
lemma orbit_bound {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]
    (f : X → Y) (hf : Function.Injective f)
    (h : ∀ (g : G) x, f (g • x) = g • f x) :
    #(Orbs G X) ≤ #(Orbs G Y) := by
  apply Cardinal.mk_le_of_injective (f := fun o : Orbs G X => cls G (f o.out))
  intro a b e
  obtain ⟨g,hg⟩ := cls_eq.mp e
  rw [← h] at hg
  exact (Quotient.out_eq a).symm.trans
    ((cls_eq.mpr ⟨g,hf hg⟩).trans (Quotient.out_eq b))

/-- The ranks immediately *below* any genuine gap cannot be equated
equivariantly. The matching at the next rank succeeds. -/
theorem wrong_rank (i j : ℕ) (hi : 1 ≤ i) (hj : i+1 < j) :
    (¬ ∃ f : R.Rank (gap i j) i → R.Rank ∅ i, Function.Injective f ∧
        ∀ (g : R.G) x, f (g • x) = g • f x) ∧
    (∃ e : R.Rank (gap i j) (i+1) ≃ R.Rank ∅ j, ∀ (g : R.G) x, e (g • x) = g • e x) := by
  refine ⟨?_, R.matchRanks i j hi hj⟩
  rintro ⟨f,hf,h⟩
  have bound := orbit_bound f hf h
  rw [R.rankOrbits _ (good_gap hi j), R.rankOrbits _ good_empty,
    seq_gap hi (show i < j by omega), seq_empty, Nat.add_sub_cancel] at bound
  have strict : StrictMono b := strictMono_nat_of_lt_succ (fun k => Cardinal.cantor (b k))
  exact not_le.mpr (strict (show i < j-1 by omega)) bound

/-- A subgroup supported by base vertices may be absent in the first
power. That very subgroup is realized in a single orbit in the second. -/
theorem rank_one_vs_two :
    ∃ H : Subgroup R.G,
      (∀ x : R.Rank ∅ 1, MulAction.stabilizer R.G x ≠ H) ∧
      ∃ y : R.Rank ∅ 2, MulAction.stabilizer R.G y = H := by
  obtain ⟨F,H,hF,hB,hH,absent⟩ := Diagnostics.rank_one_exception R (p ∅)
  have hb : F ⊆ R.ball ∅ 2 := by
    intro x hx
    exact (Nat.sub_le (p ∅ (R.ray (R.colour x))) 2).trans (hB hx)
  obtain ⟨_,s,_,he⟩ := R.realized ∅ 1 (by decide) H ⟨F,hF,hb,hH⟩
  exact ⟨H,absent,s,he⟩

#print axioms sign_test
#print axioms split
#print axioms boundary_test
#print axioms wrong_rank
#print axioms rank_one_vs_two
end GraphReview
