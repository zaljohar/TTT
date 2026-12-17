import Direct.Model

/-!
# Finite tiers and bounded numbers of selected sorts

`FiniteTTT n d E` has exactly the labels `Fin n`. The bound `d`
counts all positions in a selection, including the comprehension output.
The selections need only be increasing, so arbitrarily large gaps are allowed.
All selected windows, even in different finite restrictions, can come from
the same family of relations on the same carrier.
-/

namespace Direct
universe u
variable {M : Type u} {n m : ℕ}

/-- Evaluation in the finite language. Membership atoms use the actual
finite labels assigned to their variables. -/
def Form.evalFin (E : Fin n → Fin n → M → M → Prop) (t : ℕ → Fin n)
    (v : ℕ → M) : Form → Prop
  | .bot => False
  | .eq i j => v i = v j
  | .mem i j => E (t i) (t j) (v i) (v j)
  | .imp p q => p.evalFin E t v → q.evalFin E t v
  | .ex i p => ∃ x, p.evalFin E t (Function.update v i x)

/-- `t` assigns selected *positions* to variables. Its stratification
forces each membership atom to connect two consecutive selected positions.
The output position is also required to lie in the same selection. -/
structure FiniteTTT (n d : ℕ) (E : Fin n → Fin n → M → M → Prop) : Prop where
  ext : ∀ i j : Fin n, i < j → ∀ y z, (∀ x, E i j x y ↔ E i j x z) → y = z
  comp : ∀ m : ℕ, m ≤ d → ∀ s : Fin m → Fin n, StrictMono s →
    ∀ (t : ℕ → Fin m) (v : ℕ → M) (p : Form), p.Strat (Fin.val ∘ t) →
    ∀ (i : ℕ) (h : (t i).val + 1 < m), ∃ y, ∀ x,
      E (s (t i)) (s ⟨(t i).val+1,h⟩) x y ↔
        p.evalFin E (s ∘ t) (Function.update v i x)

theorem extendSelection {s : Fin m → ℕ} (hs : StrictMono s) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ k : Fin m, a k.val = s k := by
  let B := Finset.univ.sup s
  let a (i : ℕ) := if h : i < m then s ⟨i,h⟩ else B + i + 1
  refine ⟨a,?_,fun k => dif_pos k.isLt⟩
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases h : i+1 < m
  · have h' : i < m := by omega
    rw [show a i = s ⟨i,h'⟩ from dif_pos h', show a (i+1) = s ⟨i+1,h⟩ from dif_pos h]
    exact hs (Fin.lt_iff_val_lt_val.mpr (Nat.lt_succ_self _))
  · rw [show a (i+1) = B + (i+1) + 1 from dif_neg h]
    by_cases h' : i < m
    · rw [show a i = s ⟨i,h'⟩ from dif_pos h']
      have : s ⟨i,h'⟩ ≤ B := Finset.le_sup (Finset.mem_univ _)
      omega
    · rw [show a i = B+i+1 from dif_neg h']
      omega

/-- The padding chosen after a selection is invisible to the formula. -/
theorem Form.evalFin_reindex (E : ℕ → ℕ → M → M → Prop) (b : Fin n → ℕ)
    (s : Fin m → Fin n) (a : ℕ → ℕ) (ha : ∀ k : Fin m, a k.val = b (s k))
    (t : ℕ → Fin m) (v : ℕ → M) (p : Form) :
    p.evalFin (fun i j => E (b i) (b j)) (s ∘ t) v ↔
      p.eval E (a ∘ (Fin.val ∘ t)) v := by
  induction p generalizing v with
  | bot | eq => exact Iff.rfl
  | mem i j => simp only [evalFin, eval, Function.comp_apply, ha]
  | imp p q ih jh => exact imp_congr (ih v) (jh v)
  | ex i p ih => exact exists_congr fun x => ih (Function.update v i x)

/-- Each increasing finite restriction satisfies every finite bound. -/
theorem TTT.restrict {E : ℕ → ℕ → M → M → Prop} (h : TTT E)
    (d : ℕ) {b : Fin n → ℕ} (hb : StrictMono b) :
    FiniteTTT n d (fun i j => E (b i) (b j)) := by
  constructor
  · intro i j hij
    exact h.ext _ _ (hb hij)
  intro m _ s hs t v p hp i hi
  obtain ⟨a,ha,hb'⟩ := extendSelection (hb.comp hs)
  obtain ⟨y,hy⟩ := h.comp a (Fin.val ∘ t) ha v p hp i
  refine ⟨y,fun x => ?_⟩
  rw [Form.evalFin_reindex E b s a hb']
  have hlow : a (t i).val = b (s (t i)) := hb' _
  have hhigh : a ((t i).val+1) = b (s ⟨(t i).val+1,hi⟩) := hb' ⟨_,hi⟩
  rw [← hlow, ← hhigh]
  exact hy x

/-- One model gives coherent restrictions simultaneously for every finite
number of tiers, every finite bound, and every increasing choice of labels. -/
theorem ttt_all_restrictions :
    ∃ M : Type, Infinite M ∧ ∃ E : ℕ → ℕ → M → M → Prop, TTT E ∧
      ∀ (n d : ℕ) (b : Fin n → ℕ), StrictMono b →
        FiniteTTT n d (fun i j => E (b i) (b j)) := by
  obtain ⟨M,hm,E,h⟩ := ttt_exists
  exact ⟨M,hm,E,h,fun _ d _ hb => h.restrict d hb⟩

theorem ttt_finite_exists (n d : ℕ) :
    ∃ M : Type, Infinite M ∧ ∃ E : Fin n → Fin n → M → M → Prop, FiniteTTT n d E := by
  obtain ⟨M,hm,E,h⟩ := ttt_exists
  exact ⟨M,hm,fun i j => E i.val j.val,h.restrict d Fin.val_strictMono⟩

/-- TTT⁴[n] for every natural number n. -/
theorem ttt4_exists (n : ℕ) :
    ∃ M : Type, Infinite M ∧ ∃ E : Fin n → Fin n → M → M → Prop, FiniteTTT n 4 E :=
  ttt_finite_exists n 4

/-- The eight-tier case as a closed instance. -/
theorem ttt4_eight :
    ∃ M : Type, Infinite M ∧ ∃ E : Fin 8 → Fin 8 → M → M → Prop, FiniteTTT 8 4 E :=
  ttt4_exists 8

end Direct
