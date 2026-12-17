import Direct.Compatibility
import Direct.Matching
import Direct.Restoration
import Direct.Semantics

/-! Assembly of a single family of links on the actual graph.
All maps in this file are constructed before the selection is quantified. -/
namespace Direct
noncomputable section
open Profile
namespace Charts

variable {R : Rays} (D : Charts R)

/-- Express the rank map in the common coordinates. The unused cases
are identities, so no invalid prefix causes a choice obligation. -/
def pi (I J : Omit) (n : ℕ) : Equiv.Perm R.W := by
  classical
  exact if h : Good I ∧ Good J ∧ J ⊆ I ∧ Common I J n then
    (D.c I h.1 n).trans ((R.transRank I J n h.2.2.1 h.2.2.2).trans (D.c J h.2.1 n).symm)
  else Equiv.refl _

lemma pi_apply (I J : Omit) (n : ℕ) (a : Good I) (b : Good J)
    (h : J ⊆ I) (e : Common I J n) (x : R.W) :
    D.c J b n (D.pi I J n x) = R.transRank I J n h e (D.c I a n x) := by
  rw [pi, dif_pos (show Good I ∧ Good J ∧ J ⊆ I ∧ Common I J n from ⟨a,b,h,e⟩)]
  exact (D.c J b n).apply_symm_apply _

lemma self (I : Omit) (a : Good I) (n : ℕ) (x : R.W) : D.pi I I n x = x := by
  apply (D.c I a n).injective
  rw [D.pi_apply I I n a a (Finset.Subset.refl I) (fun _ _ => rfl), R.transSelf]

lemma compose (I J K : Omit) (n : ℕ) (a : Good I) (b : Good J) (c : Good K)
    (h : J ⊆ I) (k : K ⊆ J) (e : Common I J n) (f : Common J K n) (x : R.W) :
    D.pi J K n (D.pi I J n x) = D.pi I K n x := by
  apply (D.c K c n).injective
  rw [D.pi_apply J K n b c k f, D.pi_apply I J n a b h e,
    D.pi_apply I K n a c (k.trans h) (e.trans f), R.transCompose]

lemma link (I J : Omit) (n : ℕ) (a : Good I) (b : Good J)
    (h : J ⊆ I) (e : Common I J (n+1)) (x y : R.W) :
    (D.chain J).rel n (D.pi I J n x) (D.pi I J (n+1) y) ↔ (D.chain I).rel n x y := by
  rw [D.rel J b, D.rel I a, D.pi_apply I J n a b h (e.cut (Nat.le_succ _)),
    D.pi_apply I J (n+1) a b h e, R.transLink]

/-- Coordinates of the conjugate (8). -/
private theorem coordinates (i j : ℕ) (K : Omit) (hi : 1 ≤ i) (hj : i+1 < j)
    (a : Good (gap i j ∪ K)) (c : Good K)
    (h : gap i j ⊆ gap i j ∪ K) (k : (∅ : Omit) ⊆ K)
    (u : Common (gap i j ∪ K) (gap i j) (i+1)) (v : Common K ∅ j)
    (x : R.W) :
    D.c K c j (((D.pi (gap i j ∪ K) (gap i j) (i+1)).trans
      ((D.alpha i j).trans (D.pi K ∅ j).symm)) x) =
    ((R.transRank (gap i j ∪ K) (gap i j) (i+1) h u).trans
      ((D.a i j hi hj).trans (R.transRank K ∅ j k v).symm))
        (D.c (gap i j ∪ K) a (i+1) x) := by
  apply (R.transRank K ∅ j k v).injective
  simp only [Equiv.trans_apply]
  rw [← D.pi_apply K ∅ j c good_empty k v, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, D.alpha_apply i j hi hj,
      D.pi_apply _ _ _ a (good_gap hi j) h u]

theorem transport (i j : ℕ) (K : Omit) (hi : 1 ≤ i) (hj : i+1 < j)
    (hk : ∀ x ∈ K, j < x) :
    Intertwines (D.chain (gap i j ∪ K)) (D.chain K) (i+1) j
      ((D.pi (gap i j ∪ K) (gap i j) (i+1)).trans
       ((D.alpha i j).trans (D.pi K ∅ j).symm)) := by
  intro g x
  have lt : i < j := by omega
  have c := good_tail hi lt hk
  have a := (good_gap hi j).union c
  have h : gap i j ⊆ gap i j ∪ K := Finset.subset_union_left
  have k : (∅ : Omit) ⊆ K := Finset.empty_subset _
  have u : Common (gap i j ∪ K) (gap i j) (i+1) := prefix_gap hi lt hk
  have v : Common K ∅ j := by
    intro t ht
    rw [seq_empty, seq_eq (I := K) (t := t) (fun x hx => ht.trans_lt (hk x hx))]
  have e := D.coordinates i j K hi hj a c h k u v
  apply (D.c K c j).injective
  rw [D.act K c, e, e, D.act _ a]
  exact R.bridge i j K hi hj hk (D.a i j hi hj) (D.inter i j hi hj) h k u v g _

def atlas : Atlas R.G R.W where
  C := D.chain
  π := D.pi
  α := D.alpha
  self := D.self
  compose := D.compose
  link := D.link
  transport := D.transport

end Charts

namespace Rays
variable (R : Rays)

def charts : Charts R where
  c I h n := Classical.choice (Cardinal.eq.mp (R.rankCard I h n).symm)
  a i j hi hj := (R.matchRanks i j hi hj).choose
  inter i j hi hj := (R.matchRanks i j hi hj).choose_spec

def membership := R.charts.atlas.E

theorem tangled : TTT R.membership := R.charts.atlas.windows.ttt

end Rays
end
end Direct
