import Direct

/-! Distinguish the original graph from the countable shifted model.
Check how the two existential scopes differ from each other. -/
namespace GraphStages
open Direct Cardinal

theorem raw_uncountable : ¬ Countable realRays.W := by
  intro ct
  have h := (realRays.size 1).trans (mk_le_aleph0_iff.mpr ct)
  exact not_le.mpr (Cardinal.cantor ℵ₀) h

/-- Direct graph witness, with no model choice inside the quantifiers. -/
theorem raw_restrictions :
    ∀ n d : ℕ, ∀ b : Fin n → ℕ, StrictMono b →
      FiniteTTT n d (fun i j => realRays.membership (b i) (b j)) :=
  fun _ d _ hb => realRays.tangled.restrict d hb

/-- A single shifted countable family, with the same erased NF relation,
whose finite restriction schemes include compositions of any two
increasing selections. -/
theorem shifted_restrictions :
    ∃ (E : ℕ → ℕ → ℕ → ℕ → Prop) (f : ℕ ≃ ℕ),
      (∀ i j x y, E (i+1) (j+1) (f x) (f y) ↔ E i j x y) ∧
      NF (fun x y => E 0 1 x (f y)) ∧
      DB.Model (fun x y => E 0 1 x (f y)) ∧
      TTT E ∧
      ∀ n m d : ℕ, ∀ (b : Fin n → ℕ) (s : Fin m → Fin n),
        StrictMono b → StrictMono s →
        FiniteTTT m d (fun i j => E (b (s i)) (b (s j))) := by
  obtain ⟨E,f,tt,fin,shift,nf,db,_⟩ := Direct.end_to_end
  exact ⟨E,f,shift,nf,db,tt,fun _ _ d _ _ hb hs => fin _ d _ (hb.comp hs)⟩

/-- The two stages cannot be identified by a bijection of carriers. -/
theorem no_relabelling : ¬ Nonempty (ℕ ≃ realRays.W) := by
  rintro ⟨e⟩
  apply raw_uncountable
  apply mk_le_aleph0_iff.mp
  rw [← mk_congr e, mk_nat]

#print axioms raw_uncountable
#print axioms raw_restrictions
#print axioms shifted_restrictions
#print axioms no_relabelling
end GraphStages
