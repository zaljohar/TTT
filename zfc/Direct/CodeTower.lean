import Direct.Coding
import Direct.Tower
import Direct.Orbits

/-! Coding every finite subset of a radius ball and realizing exactly its
finite-support stabilizers in the supported tower. -/
noncomputable section
namespace Direct.Rays
open Profile Coding OrbitTheory
variable (R : Rays)

theorem ball_next (I : Omit) (n : ℕ) :
    Next R.colour R.allow (R.ball I (n+1)) (R.ball I n) := by
  intro w hw
  refine ⟨_, R.next_allow (R.colour w), ?_⟩
  intro y hy
  change p I (R.ray (R.colour y)) - n ≤ R.lev (R.colour y)
  rw [hy, R.next_lev, R.next_ray]
  change p I (R.ray (R.colour w)) - (n+1) ≤ R.lev (R.colour w) at hw
  omega

theorem rankCode (I : Omit) (n : ℕ) :
    ∃ f : ↥(R.ball I n) → R.Rank I n, Function.Injective f ∧
      ∀ (g : R.G) (x y : R.ball I n), y.val = g • x.val → f y = g • f x := by
  induction n with
  | zero =>
    refine ⟨fun x => x, fun _ _ h => h, ?_⟩
    exact fun _ _ _ h => Subtype.ext h
  | succ n ih =>
    exact (code_step R.laws (R.ball_next I n) (R.stable _) (R.stable _)
      (X := R.Rank I n) ih).1

theorem rankSetCode (I : Omit) (n : ℕ) :
    HasCodes R.G R.W (R.Rank I (n+1)) (R.ball I (n+1)) :=
  (code_step R.laws (R.ball_next I n) (R.stable _) (R.stable _)
    (X := R.Rank I n) (R.rankCode I n)).2

theorem realized (I : Omit) (n : ℕ) (hn : 1 ≤ n) :
    OrbitTheory.Realizes R.G (R.ball I (n+1)) (R.Rank I n) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨w,_⟩ := R.laws.fresh ∅ Set.finite_empty (Classical.choice R.inhabited)
      (fun _ => False)
    haveI : Nonempty R.W := ⟨w⟩
    have inner : Next R.colour R.allow (R.ball I (n+1)) (R.ball I (n+1)) := by
      intro x hx
      exact R.ball_next I (n+1) x (R.mono_ball (p I) (n+1) hx)
    exact exact_stabilizer R.laws (R.ball_next I (n+1)) inner (R.rankSetCode I n)

end Direct.Rays
