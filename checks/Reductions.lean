import Direct

/-! Additional tests of the actual reduction steps, independent of the final conjunction. -/
namespace Reductions
open Direct Filter
noncomputable section

/-- Every fixed pair increases almost everywhere, but no single coordinate sequence
can increase on the entire integer line. This detects a quantifier interchange. -/
theorem local_not_global :
    (∀ i : ℤ, ∀ᶠ (w : ℤ → ℕ) in Fubini.U, w i < w (i+1)) ∧
    ¬ (∀ᶠ (w : ℤ → ℕ) in Fubini.U, ∀ i : ℤ, w i < w (i+1)) := by
  refine ⟨Fubini.grow, ?_⟩
  intro h
  obtain ⟨w,hw⟩ := h.exists
  have aux : ∀ n : ℕ, w (-(n : ℤ)) + n ≤ w 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have step := hw (-((n+1:ℕ):ℤ))
      rw [show -((n+1:ℕ):ℤ) + 1 = -(n:ℤ) by omega] at step
      omega
  have := aux (w 0 + 1)
  omega

/-- Demand an actual witness for an arbitrary cylinder predicate without
interchanging existential quantification and an infinite intersection. -/
theorem cylinder_witness {M : Type} [Nonempty M] (P : Collapse.Env → M → Prop)
    (finite : Collapse.Cyl P) :
    (∀ᶠ w in Fubini.U, ∃ x, P w x) ↔
    ∃ r : Collapse.Rep M, ∀ᶠ w in Fubini.U, P w (r.val w) := by
  constructor
  · intro h
    exact ⟨Collapse.pick P finite, h.mono fun _ hw =>
      Collapse.pick_spec (p := P) (hp := finite) hw⟩
  · rintro ⟨r,h⟩
    exact h.mono fun w hw => ⟨r.val w,hw⟩

/-- Compare the two conclusions without using either packaged consistency theorem. -/
theorem two_reductions {M : Type} [Nonempty M] {E : ℕ → ℕ → M → M → Prop}
    (h : TTT E) :
    DB.Model (Collapse.rel E) ∧
    ∃ (N : Type) (_ : Countable N) (_ : Infinite N)
      (F : ℕ → ℕ → N → N → Prop) (f : N ≃ N),
      TTT F ∧ DB.Model (fun x y => F 0 1 x (f y)) ∧
      (∀ i x y, F i (i+1) (Erasure.up f i x) (Erasure.up f (i+1) y) ↔ F 0 1 x (f y)) := by
  obtain ⟨N,hc,hi,F,f,hF,hf⟩ := shift_model h
  exact ⟨(Collapse.model h).deBruijn, N,hc,hi,F,f,hF,(erase_types hF f hf).deBruijn,
    Erasure.mem_up f hf⟩

/-- Erasure must use the same shift on the right argument. The erased
relation determines that shift uniquely by the original typed extensionality. -/
theorem unique_shift {M : Type} {E : ℕ → ℕ → M → M → Prop} (h : TTT E)
    (f g : M → M) (same : ∀ a b, E 0 1 a (f b) ↔ E 0 1 a (g b)) :
    f = g :=
  funext fun y => h.ext 0 1 Nat.zero_lt_one _ _ (fun x => same x y)

private def shifted (e : ℕ ≃ ℕ) : ℕ ≃ ℕ := e.trans (Equiv.swap 0 1)

private theorem witness_change (e : ℕ ≃ ℕ) : e.toFun ≠ (shifted e).toFun := by
  intro h
  have h0 := congrFun h (e.symm 0)
  change e (e.symm 0) = Equiv.swap (0:ℕ) 1 (e (e.symm 0)) at h0
  simp at h0

theorem wrong_shift_changes_link :
    ∃ (E : ℕ → ℕ → ℕ → ℕ → Prop) (f g : ℕ ≃ ℕ),
      TTT E ∧ (∀ i j x y, E (i+1) (j+1) (f x) (f y) ↔ E i j x y) ∧
      DB.Model (fun x y => E 0 1 x (f y)) ∧
      ¬ (∀ x y, E 0 1 x (f y) ↔ E 0 1 x (g y)) := by
  obtain ⟨E,f,ht,hf,_,hd⟩ := nat_models
  exact ⟨E,f,shifted f,ht,hf,hd,fun same =>
    witness_change f (unique_shift ht f (shifted f) same)⟩

/-- Distinct finite restrictions must agree literally on shared lower
and upper labels. Check this on an actual non-well-order. -/
theorem integer_labels :
    ∃ M : Type, Infinite M ∧ ∃ E : ℤ → ℤ → M → M → Prop,
      ∀ (n d : ℕ) (a : Fin n → ℤ), StrictMono a →
        FiniteTTT n d (fun i j => E (a i) (a j)) :=
  ttt_ordered ℤ

#print axioms local_not_global
#print axioms cylinder_witness
#print axioms two_reductions
#print axioms unique_shift
#print axioms wrong_shift_changes_link
#print axioms integer_labels
end
end Reductions
