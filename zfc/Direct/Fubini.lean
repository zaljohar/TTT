import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Integer-indexed indiscernibility from finite Fubini products

Given a natural-valued sequence on the integers, a cylinder event depends on a
bounded interval of coordinates. We use ordered products of the cofinite
ultrafilter extension over larger and larger intervals. The resulting
ultrafilter makes each pair of successive coordinates strictly increasing.
Its shift invariance is claimed and proved **only for cylinder events**.

No globally increasing function from the integers to the naturals is required.
-/

namespace Direct.Fubini
open Filter

noncomputable section

private abbrev Env := ℤ → ℕ

private def put (a : ℤ) (x : ℕ) (w : Env) : Env :=
  fun i => if i = a then x else w i

/-- Sample in increasing order of the labels in [a,a+n), and pad by zero. -/
private def box (a : ℤ) : ℕ → Ultrafilter Env
  | 0 => pure (fun _ => 0)
  | n+1 => (hyperfilter ℕ).bind fun x => (box (a+1) n).map (put a x)

private theorem next (a : ℤ) (n : ℕ) (p : Env → Prop) :
    (∀ᶠ w in box a (n+1), p w) ↔
      ∀ᶠ x in hyperfilter ℕ, ∀ᶠ w in box (a+1) n, p (put a x w) := by
  rw [box]
  rfl

private theorem eraseFirst (a : ℤ) (n : ℕ) (p : Env → Prop)
    (h : ∀ (x : ℕ) (w : Env), p (put a x w) = p w) :
    (∀ᶠ w in box a (n+1), p w) ↔ ∀ᶠ w in box (a+1) n, p w := by
  rw [next]
  simp only [h, eventually_const]

private theorem eraseLast (a : ℤ) (n : ℕ) (p : Env → Prop)
    (h : ∀ (x : ℕ) (w : Env), p (put (a+n) x w) = p w) :
    (∀ᶠ w in box a (n+1), p w) ↔ ∀ᶠ w in box a n, p w := by
  induction n generalizing a p with
  | zero =>
    rw [show a + (↑(0:ℕ):ℤ) = a by omega] at h
    rw [eraseFirst a 0 p h, box, box]
  | succ n ih =>
    rw [next, next a n]
    apply eventually_congr
    refine Eventually.of_forall fun y => ih (a+1) (fun w => p (put a y w)) ?_
    intro x w
    have comm : put a y (put (a+1+n) x w) = put (a+(↑(n+1:ℕ):ℤ)) x (put a y w) := by
      funext i
      by_cases hi : i = a
      · have hn : i ≠ a + (↑(n+1:ℕ):ℤ) := by omega
        simp only [put, if_pos hi, if_neg hn]
      · have he : a+1+(n:ℤ) = a+(↑(n+1:ℕ):ℤ) := by omega
        simp [put, hi, he]
    exact (congrArg p comm).trans (h x (put a y w))

private theorem trim (l : ℤ) (d : ℕ) (p : Env → Prop)
    (hp : ∀ w v : Env, (∀ i, l ≤ i → i < l + d → w i = v i) → p w = p v)
    (a : ℤ) (n : ℕ) (ha : a ≤ l) (hb : l + d ≤ a + n) :
    (∀ᶠ w in box a n, p w) ↔ ∀ᶠ w in box l d, p w := by
  induction n generalizing a with
  | zero =>
    obtain rfl : a = l := by omega
    obtain rfl : d = 0 := by omega
    rfl
  | succ n ih =>
    by_cases hl : a < l
    · refine (eraseFirst a n p ?_).trans (ih (a+1) (by omega) (by omega))
      intro x w
      apply hp
      intro i hi _
      exact if_neg (by omega : i ≠ a)
    · obtain rfl : a = l := by omega
      by_cases hr : d = n+1
      · subst d
        rfl
      refine (eraseLast a n p ?_).trans (ih a le_rfl (by omega))
      intro x w
      apply hp
      intro i _ hi
      exact if_neg (by omega : i ≠ a + n)

private theorem translate (a t : ℤ) (n : ℕ) (p : Env → Prop) :
    (∀ᶠ (w : Env) in box a n, p (fun i => w (i+t))) ↔
      ∀ᶠ w in box (a-t) n, p w := by
  induction n generalizing a p with
  | zero => rw [box, box]; rfl
  | succ n ih =>
    rw [next, next]
    apply eventually_congr
    refine Eventually.of_forall fun x => ?_
    have eq : ∀ w : Env, (fun i => put a x w (i+t)) =
        put (a-t) x (fun i => w (i+t)) := by
      intro w
      funext i
      simp only [put, show i+t = a ↔ i = a-t by omega]
    simp only [eq]
    rw [show a-t+1 = a+1-t by omega]
    exact ih (a+1) (fun w => p (put (a-t) x w))

/-- Ultralimit of the products on the finite integer intervals [-k,k]. -/
def U : Ultrafilter (ℤ → ℕ) :=
  (hyperfilter ℕ).bind fun k => box (-(k : ℤ)) (2*k+1)

private theorem expand (p : Env → Prop) :
    (∀ᶠ w in U, p w) ↔
      ∀ᶠ (k : ℕ) in hyperfilter ℕ, ∀ᶠ w in box (-(k : ℤ)) (2*k+1), p w :=
  Iff.rfl

/-- Every fixed adjacent pair is increasing almost everywhere. -/
theorem grow (i : ℤ) : ∀ᶠ (w : ℤ → ℕ) in U, w i < w (i+1) := by
  rw [expand]
  apply Eventually.filter_mono Nat.hyperfilter_le_atTop
  refine eventually_atTop.mpr ⟨i.natAbs+1, fun k hk => ?_⟩
  let p : Env → Prop := fun w => w i < w (i+1)
  have hp : ∀ w v : Env, (∀ j, i ≤ j → j < i + (↑(2:ℕ):ℤ) → w j = v j) → p w = p v := by
    intro w v h
    unfold p
    rw [h i le_rfl (by omega), h (i+1) (by omega) (by omega)]
  refine (trim i 2 p hp (-(k:ℤ)) (2*k+1) (by omega) (by omega)).mpr ?_
  rw [next]
  apply Eventually.of_forall
  intro x
  rw [next]
  apply Eventually.filter_mono Nat.hyperfilter_le_atTop
  refine (eventually_gt_atTop x).mono ?_
  intro y hy
  apply Eventually.of_forall
  intro w
  simpa [p, put, show i+1 ≠ i by omega] using hy

/-- Shifting the labels does not affect the truth of a cylinder event. -/
theorem move (t : ℤ) (p : (ℤ → ℕ) → Prop)
    (hs : ∃ n : ℕ, ∀ w v : ℤ → ℕ,
      (∀ i : ℤ, -(n:ℤ) ≤ i → i ≤ n → w i = v i) → p w = p v) :
    (∀ᶠ (w : ℤ → ℕ) in U, p (fun i => w (i+t))) ↔ ∀ᶠ w in U, p w := by
  obtain ⟨n, hn⟩ := hs
  have hp : ∀ w v : Env, (∀ j, -(n:ℤ) ≤ j → j < -(n:ℤ) + (↑(2*n+1:ℕ):ℤ) →
      w j = v j) → p w = p v := by
    intro w v h
    apply hn
    intro i hi hi'
    exact h i hi (by omega)
  rw [expand, expand]
  apply eventually_congr
  apply Eventually.filter_mono Nat.hyperfilter_le_atTop
  refine eventually_atTop.mpr ⟨n+t.natAbs, fun k hk => ?_⟩
  exact (translate (-(k:ℤ)) t (2*k+1) p).trans
    ((trim (-(n:ℤ)) (2*n+1) p hp (-(k:ℤ)-t) (2*k+1) (by omega) (by omega)).trans
      (trim (-(n:ℤ)) (2*n+1) p hp (-(k:ℤ)) (2*k+1) (by omega) (by omega)).symm)

end
end Direct.Fubini
