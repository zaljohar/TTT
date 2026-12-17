import Direct.Assembly
import Direct.Rays
import Direct.Collapse
import Direct.Infinity
import Direct.Calculus

/-! Closed endpoints. The first uses the actual graph of rays.
The second uses the finite-coordinate quotient on this very structure. -/
namespace Direct
noncomputable section

/-- There is no structure, infinitude or graph hypothesis in this statement. -/
theorem ttt_exists :
    ∃ M : Type, Infinite M ∧ ∃ E : ℕ → ℕ → M → M → Prop, TTT E := by
  haveI := realRays.nonempty_vertices
  exact ⟨realRays.W, realRays.tangled.infinite, realRays.membership, realRays.tangled⟩

/-- Semantic existence with both named and locally typed binder presentations. -/
theorem nf_exists :
    ∃ N : Type, Infinite N ∧ ∃ R : N → N → Prop, NF R ∧ DB.Model R := by
  obtain ⟨M, hm, E, hE⟩ := ttt_exists
  obtain ⟨N, hn, R, hR⟩ := nf_of_ttt hE
  exact ⟨N, hR.infinite, R, hR, hR.deBruijn⟩

/-- Consistency for the displayed object calculus by soundness. -/
theorem nf_consistent : ¬ DB.Derives [] .bot := by
  obtain ⟨N, hn, R, -, model⟩ := nf_exists
  exact model.consistent
end
end Direct
