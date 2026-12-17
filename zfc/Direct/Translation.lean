import Direct.Tower
import Direct.Atlas

/-! Local translations on supported towers for lists with a common prefix.
The recursion records both directions at each rank. -/

noncomputable section
namespace Direct.Rays
open Profile Locality

variable (R : Rays)

def tau (I J : Omit) := R.move (fun l => p J l - p I l)

private theorem shiftProfile (I J : Omit) (h : J ⊆ I) :
    p J = fun l => p I l + (p J l - p I l) := by
  funext l
  exact (Nat.add_sub_of_le (p_anti h l)).symm

private theorem initial (a b d : ℕ → ℕ) (eq : b = fun l => a l + d l) :
    ∃ f : R.region a ≃ R.region b,
      Along R.G (R.region a) (R.move d) f ∧
      Along R.G (R.region b) (R.undo d) f.symm ∧
      ∀ x, (f x).val = R.move d x.val := by
  subst b
  exact ⟨R.baseEquiv a d, R.base_along a d, R.base_along_inverse a d,
    fun _ => rfl⟩

private theorem baseMap (I J : Omit) (h : J ⊆ I) :
    ∃ f : R.region (p I) ≃ R.region (p J),
      Along R.G (R.region (p I)) (R.tau I J) f ∧
      Along R.G (R.region (p J)) (R.undo (fun l => p J l - p I l)) f.symm ∧
      ∀ x, (f x).val = R.tau I J x.val :=
  R.initial _ _ _ (shiftProfile I J h)

private theorem room (I J : Omit) (n : ℕ) (e : Common I J n) :
    ∀ l, 0 < p J l - p I l → n ≤ p I l := by
  intro l hl
  rcases prefix_p e l with heq | h
  · omega
  · exact h.1

private theorem joint_back (a b d : ℕ → ℕ) (n : ℕ)
    (eq : b = fun l => a l + d l) (h : ∀ l, 0 < d l → n+1 ≤ a l) :
    Joint R.G (R.region (fun l => b l - n)) (R.region (fun l => b l - (n+1)))
      (R.undo d) := by
  subst b
  exact R.joint_inverse a d n h

private structure Maps (I J : Omit) (n : ℕ) where
  f : R.Rank I n ≃ R.Rank J n
  along : Along R.G (R.ball I n) (R.tau I J) f
  back : Along R.G (R.ball J n) (R.undo (fun l => p J l - p I l)) f.symm

private def above (I J : Omit) (n : ℕ) (h : J ⊆ I) (e : Common I J (n+1))
    (m : R.Maps I J n) : R.Maps I J (n+1) :=
  let d := fun l => p J l - p I l
  let f : Step R.G (R.ball I n) (R.ball I (n+1)) (R.tau I J) m.f :=
    ⟨R.covered I n, R.separate (p I) n, m.along, R.joint (p I) d n (room I J _ e)⟩
  let g : Step R.G (R.ball J n) (R.ball J (n+1)) (R.undo d) m.f.symm :=
    ⟨R.covered J n, R.separate (p J) n, m.back,
      R.joint_back (p I) (p J) d n (shiftProfile I J h) (room I J _ e)⟩
  ⟨lift f g, lift_along f g, lift_along_symm f g⟩

private def maps (I J : Omit) (h : J ⊆ I) : ∀ n : ℕ, Common I J n → R.Maps I J n
  | 0, _ =>
    ⟨(R.baseMap I J h).choose, (R.baseMap I J h).choose_spec.1,
      (R.baseMap I J h).choose_spec.2.1⟩
  | n+1, e => R.above I J n h e (maps I J h n (fun t ht => e t (Nat.le_succ_of_le ht)))

def transRank (I J : Omit) (n : ℕ) (h : J ⊆ I) (e : Common I J n) :
    R.Rank I n ≃ R.Rank J n :=
  (R.maps I J h n e).f

theorem transAlong (I J : Omit) (n : ℕ) (h : J ⊆ I) (e : Common I J n) :
    Along R.G (R.ball I n) (R.tau I J) (R.transRank I J n h e) :=
  (R.maps I J h n e).along

theorem transBase (I J : Omit) (h : J ⊆ I) (e : Common I J 0) (x : R.region (p I)) :
    (show R.region (p J) from R.transRank I J 0 h e x).val = R.tau I J x.val :=
  (R.baseMap I J h).choose_spec.2.2 x

theorem transLink (I J : Omit) (n : ℕ) (h : J ⊆ I) (e : Common I J (n+1))
    (e' : Common I J n) (x : R.Rank I n) (y : R.Rank I (n+1)) :
    (R.base J).inc R.W n (R.transRank I J n h e' x) (R.transRank I J (n+1) h e y)
    ↔ (R.base I).inc R.W n x y := by
  change R.transRank I J n h e' x ∈ (R.transRank I J n h e') ''
    (show SPow R.G R.W (R.Rank I n) from y).val ↔ _
  exact (R.transRank I J n h e').injective.mem_set_image

end Direct.Rays
