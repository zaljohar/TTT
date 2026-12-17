import Direct.Model
import Direct.RamseyRoute
import Direct.Diagnostics
import Direct.Naturals
import Direct.Finite
import Direct.Ordered

/-!
# Joint statement on a common carrier

The full family, every finite selection and the membership relation of NF
are obtained together. The final conjunct concerns the explicit proof
calculus of Direct.Calculus.
-/
namespace Direct

theorem end_to_end :
    ∃ (E : ℕ → ℕ → ℕ → ℕ → Prop) (f : ℕ ≃ ℕ),
      TTT E ∧
      (∀ (n d : ℕ) (b : Fin n → ℕ), StrictMono b →
        FiniteTTT n d (fun i j => E (b i) (b j))) ∧
      (∀ i j x y, E (i+1) (j+1) (f x) (f y) ↔ E i j x y) ∧
      NF (fun x y => E 0 1 x (f y)) ∧
      DB.Model (fun x y => E 0 1 x (f y)) ∧
      ¬ DB.Derives [] .bot := by
  obtain ⟨E,f,ht,hf,hn,hd⟩ := nat_models
  exact ⟨E,f,ht,fun _ d _ hb => ht.restrict d hb,hf,hn,hd,hd.consistent⟩

end Direct
