import Direct.Compact
import Direct.SatDef
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Nat

/-! Countably saturated elementary models via the ultrapower on ℕ.
We only need single-variable realization of arbitrary countable types
with parameters. The diagonalization does not assume a finite language. -/
namespace Direct
open Filter

variable {M : Type} [Nonempty M]

/-- At coordinate n satisfy the longest realizable initial segment of length
at most n. Every fixed initial segment is realizable on an ultrafilter-large
set, so the resulting function satisfies each test almost everywhere. -/
theorem diagonal {ι : Type} [Countable ι]
    (P : ι → ℕ → M → Prop)
    (fin : ∀ F : Finset ι, ∀ᶠ n in hyperfilter ℕ, ∃ x, ∀ a ∈ F, P a n x) :
    ∃ f : ℕ → M, ∀ a, ∀ᶠ n in hyperfilter ℕ, P a n (f n) := by
  classical
  obtain ⟨r,inj⟩ := Countable.exists_injective_nat ι
  let seg (n k : ℕ) := ∃ x, ∀ a, r a < k → P a n x
  have seg_ae (k : ℕ) : ∀ᶠ n in hyperfilter ℕ, seg n k := by
    have fs : (r ⁻¹' Set.Iio k).Finite := (Set.finite_Iio k).preimage inj.injOn
    refine (fin fs.toFinset).mono ?_
    rintro n ⟨x,hx⟩
    exact ⟨x,fun a ha => hx a (fs.mem_toFinset.mpr ha)⟩
  let best (n : ℕ) := Nat.findGreatest (seg n) n
  have s0 (n : ℕ) : seg n 0 := by
    obtain ⟨x⟩ := ‹Nonempty M›
    exact ⟨x,fun a h => False.elim (Nat.not_lt_zero _ h)⟩
  have spec (n : ℕ) : seg n (best n) := Nat.findGreatest_spec (Nat.zero_le n) (s0 n)
  refine ⟨fun n => Classical.choose (spec n),fun a => ?_⟩
  have large : ∀ᶠ n in hyperfilter ℕ, r a + 1 ≤ n :=
    (eventually_ge_atTop (r a + 1)).filter_mono Nat.hyperfilter_le_atTop
  refine ((seg_ae (r a + 1)).and large).mono ?_
  intro n h
  apply Classical.choose_spec (spec n) a
  exact lt_of_not_ge fun bad =>
    Nat.findGreatest_is_greatest (show best n < r a + 1 from Nat.lt_succ_of_le bad) h.2 h.1

/-- Realize a countable type using representatives of its parameters.
The one point selected for any finite family need only work on a large set
of indices. A single index-dependent representative then works for the whole type. -/
private theorem realize {N : Type} (R : ℕ → ℕ → N → N → Prop)
    (E : ℕ → ℕ → ℕ → M → M → Prop) (mk : (ℕ → M) → N)
    (surj : Function.Surjective mk)
    (los : ∀ (p : Test) (v : ℕ → ℕ → M),
      p.eval R (mk ∘ v) ↔ ∀ᶠ n in hyperfilter ℕ, p.eval (E n) (fun j => v j n)) :
    Saturated R := by
  classical
  intro ι _ p v i fin
  let w (a : ι) (j : ℕ) := Classical.choose (surj (v a j))
  have hw (a : ι) : mk ∘ w a = v a :=
    funext fun j => Classical.choose_spec (surj (v a j))
  let P (a : ι) (n : ℕ) (x : M) :=
    (p a).eval (E n) (Function.update (fun j => w a j n) (i a) x)
  have truth (a : ι) (f : ℕ → M) :
      (p a).eval R (Function.update (v a) (i a) (mk f)) ↔
      ∀ᶠ n in hyperfilter ℕ, P a n (f n) := by
    rw [← hw a, ← Function.comp_update, los]
    apply eventually_congr
    refine Eventually.of_forall fun n => ?_
    have u := Function.comp_update (fun h : ℕ → M => h n) (w a) (i a) f
    exact iff_of_eq (congrArg (fun q => (p a).eval (E n) q) u)
  have lifted (F : Finset ι) : ∀ᶠ n in hyperfilter ℕ, ∃ x, ∀ a ∈ F, P a n x := by
    obtain ⟨y,h⟩ := fin F
    obtain ⟨f,rfl⟩ := surj y
    have all : ∀ᶠ n in hyperfilter ℕ, ∀ a ∈ F, P a n (f n) :=
      (eventually_all_finset F).mpr fun a ha => (truth a f).mp (h a ha)
    exact all.mono fun n hn => ⟨f n,hn⟩
  obtain ⟨f,hf⟩ := diagonal P lifted
  exact ⟨mk f,fun a => (truth a f).mpr (hf a)⟩


/-- A countably incomplete ultrafilter on the naturals suffices here. -/
theorem saturatedProduct (E : ℕ → ℕ → ℕ → M → M → Prop) :
    Saturated (Compact.rel (hyperfilter ℕ) E) :=
  realize _ E (Compact.mk (hyperfilter ℕ)) (Compact.surj _) (Compact.test_los _ _)

/-- Form the ultrapower of the ambiguous model before the back-and-forth
construction. The strata, the shift scheme and all their instances persist. -/
theorem saturatedModel {E : ℕ → ℕ → M → M → Prop} (ht : TTT E) (ha : Ramsey.Ambiguous E) :
    ∃ N : Type, Nonempty N ∧ ∃ R : ℕ → ℕ → N → N → Prop,
      TTT R ∧ Ramsey.Ambiguous R ∧ Saturated R := by
  let A := fun _ : ℕ => E
  let U := hyperfilter ℕ
  obtain ⟨m⟩ := ‹Nonempty M›
  exact ⟨Compact.Model U M, ⟨Compact.mk U (fun _ => m)⟩, Compact.rel U A,
    Compact.ttt U A (fun _ => ht),
    Compact.ambiguous U A (fun _ => ha), saturatedProduct A⟩

end Direct
