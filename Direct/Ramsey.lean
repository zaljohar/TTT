import Direct.Test
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Data.Finset.Max

/-!
# Infinite Ramsey and finite fragments of typical ambiguity

Take the colour of an increasing r-tuple to be a finite vector of truth
values. A free ultrafilter chooses one colour. The thinning argument below
produces an actual increasing sequence, homogeneous on *all* increasing
r-subtuples. During thinning, finite tuples are stored in reverse order.
-/

namespace Direct.Ramsey
open Filter

private def Large : ℕ → (List ℕ → Prop) → List ℕ → Prop
  | 0, P, l => P l
  | n+1, P, l => ∀ᶠ k in hyperfilter ℕ, Large n P (k :: l)

/-- The iterated ultrafilter assigns each bit its limiting truth value. -/
private lemma limit (n : ℕ) (P : List ℕ → Prop) (l : List ℕ) :
    Large n (fun t => P t ↔ Large n P l) l := by
  induction n generalizing l with
  | zero => exact Iff.rfl
  | succ n ih =>
    let Q := fun k => Large n P (k :: l)
    have same : ∀ᶠ k in hyperfilter ℕ, Q k ↔ Large (n+1) P l := by
      by_cases h : Large (n+1) P l
      · exact (show ∀ᶠ k in hyperfilter ℕ, Q k from h).mono
          (fun _ hk => iff_of_true hk h)
      · have hn : ∀ᶠ k in hyperfilter ℕ, ¬Q k := Ultrafilter.eventually_not.mpr h
        exact hn.mono (fun _ hk => iff_of_false hk h)
    rw [Large]
    refine same.mono fun k hk => ?_
    rw [← propext hk]
    exact ih (k::l)

private lemma large_all {ι : Type*} [Finite ι] (P : ι → List ℕ → Prop)
    (n : ℕ) (l : List ℕ) (h : ∀ i, Large n (P i) l) :
    Large n (fun t => ∀ i, P i t) l := by
  induction n generalizing l with
  | zero => exact h
  | succ n ih =>
    have h' : ∀ᶠ k in hyperfilter ℕ, ∀ i, Large n (P i) (k :: l) :=
      eventually_all.mpr h
    exact h'.mono fun k hk => ih (k :: l) hk

/-- Every partial choice of at most r entries can still be completed
to the target colour on a large set of later choices. -/
private def Valid (r : ℕ) (P : List ℕ → Prop) (l : List ℕ) : Prop :=
  ∀ t : List ℕ, t.Sublist l → t.length ≤ r → Large (r - t.length) P t

private theorem extend {r : ℕ} {P : List ℕ → Prop} {l : List ℕ}
    (ok : Valid r P l) :
    ∃ k, (∀ j ∈ l, j < k) ∧ Valid r P (k :: l) := by
  have bigger : ∀ᶠ k in hyperfilter ℕ, ∀ j ∈ l, j < k := by
    simp only [← List.mem_toFinset (l := l)]
    exact (Finset.eventually_all _).mpr fun j _ =>
      (eventually_gt_atTop j).filter_mono Nat.hyperfilter_le_atTop
  have good : ∀ᶠ k in hyperfilter ℕ, ∀ t ∈ l.sublists.toFinset,
      t.length < r → Large (r - (k :: t).length) P (k :: t) := by
    apply (Finset.eventually_all _).mpr
    intro t ht
    by_cases lt : t.length < r
    · have e := ok t (List.mem_sublists.mp (List.mem_toFinset.mp ht)) lt.le
      rw [show r - t.length = (r - (t.length + 1)) + 1 by omega, Large] at e
      exact e.mono fun k hk _ => hk
    · exact Eventually.of_forall fun _ h => (lt h).elim
  obtain ⟨k,hk,hg⟩ := (bigger.and good).exists
  refine ⟨k,hk,?_⟩
  intro t ht len
  rcases List.sublist_cons_iff.mp ht with h | ⟨u,rfl,hu⟩
  · exact ok _ h len
  · exact hg _ (List.mem_toFinset.mpr (List.mem_sublists.mpr hu)) len

private theorem thin {r : ℕ} {P : List ℕ → Prop} (large : Large r P []) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ u : ℕ → ℕ, StrictMono u →
      P (((List.range r).map (s ∘ u)).reverse) := by
  let St := {l : List ℕ // Valid r P l}
  have empty : Valid r P [] := by
    intro t ht _
    have e : t = [] := List.sublist_nil.mp ht
    subst t
    exact large
  let pick (l : St) := (extend l.property).choose
  let step (l : St) : St := ⟨pick l :: l.val, (extend l.property).choose_spec.2⟩
  let seq : ℕ → St := Nat.rec (motive := fun _ => St) ⟨[],empty⟩ (fun _ => step)
  let s (n : ℕ) := pick (seq n)
  have cons (n : ℕ) : (seq (n+1)).val = s n :: (seq n).val := by
    simp [s, seq, step]
  have inc {m n : ℕ} (h : m ≤ n) : (seq m).val.Sublist (seq n).val := by
    induction h with
    | refl => exact List.Sublist.refl _
    | @step n _ ih => rw [cons]; exact ih.cons (s n)
  have sm : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact (extend (seq (n+1)).property).choose_spec.1 (s n) (by rw [cons]; simp)
  refine ⟨s,sm,?_⟩
  intro u hu
  have sub (m n : ℕ) (h : ∀ i < m, u i < n) :
      ((List.range m).map (s ∘ u)).reverse.Sublist (seq n).val := by
    induction m generalizing n with
    | zero => exact List.nil_sublist _
    | succ m ih =>
      have h' := ih (u m) (fun i hi => hu hi)
      have e := inc (show u m + 1 ≤ n from h m (Nat.lt_succ_self m))
      rw [cons] at e
      rw [List.range_succ, List.map_append, List.reverse_append]
      exact (h'.cons₂ (s (u m))).trans e
  have hr := sub r (u r) (fun i hi => hu hi)
  have done := (seq (u r)).property _ hr (by simp)
  simpa only [List.length_reverse, List.length_map, List.length_range, Nat.sub_self, Large] using done

/-- Infinite Ramsey's theorem for finite vectors of truth values. -/
theorem homogeneous {ι : Type*} [Finite ι] (r : ℕ) (P : ι → List ℕ → Prop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ u v : ℕ → ℕ, StrictMono u → StrictMono v →
      ∀ i, P i ((List.range r).map (s ∘ u)) ↔ P i ((List.range r).map (s ∘ v)) := by
  let q := fun i t => P i (List.reverse t)
  let good := fun i t => q i t ↔ Large r (q i) []
  have h := large_all good r [] (fun i => limit r (q i) [])
  obtain ⟨s,hs,uniform⟩ := thin h
  refine ⟨s,hs,fun u v hu hv i => ?_⟩
  have a := uniform u hu i
  have b := uniform v hv i
  simpa only [good, q, List.reverse_reverse] using Iff.trans a (Iff.symm b)

universe u
variable {M : Type u}

private def width : Test → ℕ
  | .bot | .eq _ _ => 0
  | .rel i j _ _ => max i j + 1
  | .imp p q => max (width p) (width q)
  | .ex _ p => width p

private def atLabel (l : List ℕ) (i : ℕ) : ℕ :=
  if h : i < l.length then l[i] else 0

private lemma at_range (s : ℕ → ℕ) (r i : ℕ) (h : i < r) :
    atLabel ((List.range r).map s) i = s i := by
  simp [atLabel, h]

private theorem window (E : ℕ → ℕ → M → M → Prop) (s : ℕ → ℕ)
    (p : Test) (r : ℕ) (hr : width p ≤ r) (v : ℕ → M) :
    p.eval (fun i j => E (atLabel ((List.range r).map s) i)
      (atLabel ((List.range r).map s) j)) v ↔ p.eval (fun i j => E (s i) (s j)) v := by
  induction p generalizing v with
  | bot | eq => exact Iff.rfl
  | rel i j x y =>
    simp only [width] at hr
    simp only [Test.eval, at_range s r i (by omega), at_range s r j (by omega)]
  | imp p q ih jh =>
    simp only [width, max_le_iff] at hr
    exact imp_congr (ih hr.1 v) (jh hr.2 v)
  | ex x p ih => exact exists_congr fun _ => ih hr _

theorem eval_shift (E : ℕ → ℕ → M → M → Prop) (v : ℕ → M) (p : Test) :
    p.shift.eval E v ↔ p.eval (fun i j => E (i+1) (j+1)) v := by
  induction p generalizing v with
  | bot | eq | rel => exact Iff.rfl
  | imp p q ih jh => exact imp_congr (ih v) (jh v)
  | ex x p ih => exact exists_congr fun _ => ih _

/-- An actual reindexing witnesses any finite fragment of the ambiguity
scheme, simultaneously with all its reindexed TTT instances. -/
theorem finite_ambiguity (E : ℕ → ℕ → M → M → Prop) (S : Finset Test) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ p ∈ S,
      ((∀ v, Test.eval (fun i j => E (s i) (s j)) v p) ↔
        ∀ v, Test.eval (fun i j => E (s i) (s j)) v p.shift) := by
  let r := S.sup width
  let P : ↥S → List ℕ → Prop := fun p l =>
    ∀ v, Test.eval (fun i j => E (atLabel l i) (atLabel l j)) v p.val
  obtain ⟨s,hs,h⟩ := homogeneous r P
  refine ⟨s,hs,?_⟩
  intro p hp
  have hr : width p ≤ r := Finset.le_sup hp
  have e := h id Nat.succ strictMono_id (strictMono_nat_of_lt_succ (fun i => Nat.lt_succ_self _)) ⟨p,hp⟩
  exact (forall_congr' (window E (s ∘ id) p r hr)).symm.trans
    (e.trans ((forall_congr' (window E (s ∘ Nat.succ) p r hr)).trans
      (forall_congr' (fun v => (eval_shift (fun i j => E (s i) (s j)) v p).symm))))

end Direct.Ramsey
