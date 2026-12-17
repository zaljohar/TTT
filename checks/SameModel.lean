import Direct.Model

/-! Independent semantic tests, using one fixed graph and one named E.
No unpacking of a fresh existential model in any test. -/

noncomputable section
namespace GraphSemantics
open Direct Direct.Profile

abbrev R := Direct.realRays
abbrev W := R.W
abbrev E := R.membership
abbrev A := R.charts.atlas

/-- Control for vacuity. The bare scheme has an empty model. -/
theorem empty_control : TTT (fun (_ _ : ℕ) (_ _ : Empty) => False) where
  ext := by intro _ _ _ y; exact nomatch y
  comp := by intro _ _ _ v; exact nomatch v 0

/-- The concrete construction discharges nonemptiness separately. -/
theorem nonvacuous : Infinite W ∧ TTT E := by
  let _ := R.nonempty_vertices
  exact ⟨R.tangled.infinite, R.tangled⟩

/-- Uniqueness for every formula, every selection and every valuation,
on the same named structure. -/
theorem unique_sets (s t : ℕ → ℕ) (hs : StrictMono s) (v : ℕ → W)
    (p : Form) (hp : p.Strat t) (i : ℕ) :
    ∃! y, ∀ x, E (s (t i)) (s (t i + 1)) x y ↔ p.eval E (s ∘ t) (Function.update v i x) := by
  obtain ⟨y,hy⟩ := R.tangled.comp s t hs v p hp i
  exact ⟨y,hy,fun z hz => R.tangled.ext _ _ (hs (Nat.lt_succ_self _)) z y
    (fun x => (hz x).trans (hy x).symm)⟩

def andF (p q : Form) : Form := .imp (.imp p (.imp q .bot)) .bot
def first : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 5
  | k+3 => 7+k

def second (j : ℕ) : ℕ → ℕ
  | 0 => 2
  | 1 => 5
  | k+2 => j+k

lemma first_mono : StrictMono first := by
  apply strictMono_nat_of_lt_succ
  rintro (_|_|_|n) <;> simp [first]

lemma second_mono (j : ℕ) (hj : 5 < j) : StrictMono (second j) := by
  apply strictMono_nat_of_lt_succ
  rintro (_|_|n) <;> simp [second,hj]

def predicate (a b x : W) :=
  E 0 2 a x ∧ ∃ z, E 2 5 x z ∧ E 5 7 z b

/-- The 0,2,5,7 example produces y at label 5 by an impredicative
definition quantifying at label 5. Reuse that *same* y as a parameter
in 2,5,j for all j > 5 at once, without any change of coordinates. -/
theorem reuse (a b : W) :
    ∃ y : W, (∀ x, E 2 5 x y ↔ predicate a b x) ∧
      ∀ j, 5 < j → ∀ c : W, ∃! w, ∀ x,
        E 2 5 x w ↔ (predicate a b x → E 5 j y c) := by
  let p : Form := andF (.mem 0 1) (.ex 2 (andF (.mem 1 2) (.mem 2 3)))
  let v : ℕ → W := fun i => if i = 0 then a else b
  obtain ⟨y,hy,_⟩ := unique_sets first id first_mono v p
    (by simp [p,andF,Form.Strat]) 1
  have h : ∀ x, E 2 5 x y ↔ predicate a b x := by
    intro x
    simpa [predicate, p, andF, Form.eval, Function.update_apply, v, first] using hy x
  refine ⟨y,h,?_⟩
  intro j hj c
  let q : Form := .imp (.mem 0 1) (.mem 1 2)
  let v' : ℕ → W := fun i => if i = 1 then y else c
  have h' := unique_sets (second j) id (second_mono j hj) v' q
    (by simp [q,Form.Strat]) 0
  simpa [q, Form.eval, Function.update_apply, v', second, h] using h'

/-- Neither full external comprehension nor a triangle of successive
memberships is being proved. -/
theorem negative_controls (i j : ℕ) :
    (¬ ∀ P : W → Prop, ∃ y, ∀ x, E i j x y ↔ P x) ∧
    (¬ ∃ t, (Form.imp (.mem 0 1) (.imp (.mem 1 2) (.mem 0 2))).Strat t) := by
  constructor
  · intro full
    obtain ⟨y,hy⟩ := full (fun x => ¬E i j x x)
    exact absurd (hy y) (fun e => (fun f => f (e.mpr f)) (fun p => (e.mp p) p))
  · rintro ⟨t,h⟩
    simp only [Form.Strat] at h
    omega

/-- A single choice of bottom coordinate determines *all* higher
coordinates of a simultaneous realization. This allows no independent
redrawing of a shared tier at adjacent gaps. -/
theorem unique_restoration (I : Omit) (hI : Good I) :
    ∃! θ : ℕ → Equiv.Perm W, θ 0 = A.π I ∅ 0 ∧
      ∀ t x y, E (seq I t) (seq I (t+1)) (θ t x) (θ (t+1) y) ↔
        (A.C I).rel t x y := by
  obtain ⟨θ,h0,h⟩ := A.realizes hI
  have z := h0 0 (fun a ha => lt_of_lt_of_le (by decide : 0 < 2) (hI a ha))
  refine ⟨θ,⟨z,h⟩,?_⟩
  rintro ψ ⟨ψ0,e⟩
  funext n
  induction n with
  | zero => exact ψ0.trans z.symm
  | succ t ih =>
    apply Equiv.ext
    intro y
    apply R.tangled.ext _ _ (strict I (Nat.lt_succ_self t))
    intro x
    obtain ⟨w,rfl⟩ := (ψ t).surjective x
    exact (e t w y).trans (by rw [ih]; exact (h t w y).symm)

/-- Explicit two-gap interface of manuscript page 12.
One common θ 3 appears at label 4 on both links. -/
theorem shared :
    let I := gap 2 4 ∪ gap 4 6
    ∃ θ : ℕ → Equiv.Perm W,
      (∀ x y, E 2 4 (θ 2 x) (θ 3 y) ↔ (A.C I).rel 2 x y) ∧
      (∀ x y, E 4 6 (θ 3 x) (θ 4 y) ↔ (A.C I).rel 3 x y) := by
  let I := gap 2 4 ∪ gap 4 6
  have hI : Good I := (good_gap (by decide : 1 ≤ 2) 4).union (good_gap (by decide) 6)
  obtain ⟨θ,⟨_,h⟩,_⟩ := unique_restoration I hI
  have e2 : seq I 2 = 2 := by exact seq_p hI (l:=2) (by decide)
  have e3 : seq I 3 = 4 := by exact seq_p hI (l:=4) (by decide)
  have e4 : seq I 4 = 6 := by exact seq_p hI (l:=6) (by decide)
  exact ⟨θ,by simpa only [e2,e3] using h 2, by simpa only [e3,e4] using h 3⟩

#print axioms empty_control
#print axioms nonvacuous
#print axioms unique_sets
#print axioms reuse
#print axioms negative_controls
#print axioms unique_restoration
#print axioms shared
end GraphSemantics
