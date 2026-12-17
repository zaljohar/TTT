import Direct.Compact
import Direct.Finite

/-!
# Linearly ordered labels of any universe

The compactness corollary on page 12. Use a single ultrafilter above the
tails of the finite subsets of the label order. At coordinate F, the label
a is interpreted by the number of elements of F strictly below a. On any
fixed finite increasing list this map is eventually strictly increasing.
Only the comparison with a reindexing depends on the list. The resulting
relation is fixed before the finite list is chosen.
-/
namespace Direct
open Filter

noncomputable section
universe u
variable {L : Type u} [LinearOrder L] {M : Type}
namespace Ordered

def pos (S : Finset L) (x : L) : ℕ := (S.filter (· < x)).card

theorem monotone_on {S : Finset L} {x y : L} (hx : x ∈ S) (h : x < y) :
    pos S x < pos S y := by
  apply Finset.card_lt_card
  constructor
  · intro z hz
    obtain ⟨hzs,hzx⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzs, lt_trans hzx h⟩
  · intro sub
    have he := sub (Finset.mem_filter.mpr ⟨hx,h⟩)
    exact (lt_irrefl x) (Finset.mem_filter.mp he).2

/-- Every finite list agrees almost everywhere with a family of
increasing reindexings of the naturals. -/
theorem indices (U : Ultrafilter (Finset L)) (hu : U.toFilter ≤ atTop)
    {n : ℕ} {b : Fin n → L} (hb : StrictMono b) :
    ∃ s : Finset L → ℕ → ℕ, (∀ S, StrictMono (s S)) ∧
      ∀ᶠ S in U, ∀ i, s S (i : Fin n).val = pos S (b i) := by
  let B := Finset.univ.image b
  have aux (S : Finset L) :
      ∃ r : ℕ → ℕ, StrictMono r ∧ (B ⊆ S → ∀ i : Fin n, r i.val = pos S (b i)) := by
    by_cases h : B ⊆ S
    · have hs : StrictMono (pos S ∘ b) := by
        intro i j hij
        exact monotone_on (h (Finset.mem_image_of_mem b (Finset.mem_univ i))) (hb hij)
      obtain ⟨r,hr,he⟩ := extendSelection hs
      exact ⟨r,hr,fun _ => he⟩
    · exact ⟨id,strictMono_id,fun hb' => (h hb').elim⟩
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice aux
  refine ⟨s,fun S => (hs S).1,?_⟩
  exact ((eventually_ge_atTop B).filter_mono hu).mono fun S h => (hs S).2 h

open Compact

def links (U : Ultrafilter (Finset L)) (E : ℕ → ℕ → M → M → Prop)
    (i j : L) : Model U M → Model U M → Prop :=
  rel U (fun S _ _ => E (pos S i) (pos S j)) 0 0

theorem restrict [Nonempty M] (U : Ultrafilter (Finset L)) (hu : U.toFilter ≤ atTop)
    {E : ℕ → ℕ → M → M → Prop} (he : TTT E)
    {n : ℕ} (d : ℕ) {b : Fin n → L} (hb : StrictMono b) :
    FiniteTTT n d (fun i j => links U E (b i) (b j)) := by
  obtain ⟨s,hs,ha⟩ := indices U hu hb
  let D := fun S i j => E (s S i) (s S j)
  have H : TTT (rel U D) := ttt U D (fun S => reindex he (hs S))
  have equal : (fun i j => links U E (b i) (b j)) =
      (fun i j : Fin n => rel U D i.val j.val) := by
    funext i j x y
    obtain ⟨a,rfl⟩ := surj U x
    obtain ⟨c,rfl⟩ := surj U y
    apply propext
    unfold links
    rw [rel_mk,rel_mk]
    exact eventually_congr (ha.mono fun S h => by simp only [D,h i,h j])
  rw [equal]
  exact H.restrict d Fin.val_strictMono

omit [LinearOrder L] in
theorem infinite (U : Ultrafilter (Finset L)) [Infinite M] : Infinite (Model U M) := by
  apply Infinite.of_injective (fun a : M => mk U (fun _ => a))
  intro x y he
  exact eventually_const.mp ((mk_eq U _ _).mp he)

end Ordered

/-- The same links work for every increasing list in any linear order,
with no bound on the number of positions a formula may use. -/
theorem ttt_ordered (L : Type u) [LinearOrder L] :
    ∃ N : Type u, Infinite N ∧ ∃ F : L → L → N → N → Prop,
      ∀ (n d : ℕ) (b : Fin n → L), StrictMono b →
        FiniteTTT n d (fun i j => F (b i) (b j)) := by
  obtain ⟨M,hi,E,he⟩ := ttt_exists
  let U : Ultrafilter (Finset L) := Ultrafilter.of atTop
  exact ⟨Compact.Model U M,Ordered.infinite U,Ordered.links U E,
    fun _ d _ hb => Ordered.restrict U (Ultrafilter.of_le _) he d hb⟩

end
end Direct
