import Direct.GraphLaws
import Direct.Locality
import Direct.Support
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.GroupTheory.GroupAction.Basic

/-! Orbit counting and matching for the supported powers construction. -/
noncomputable section
open Cardinal MulAction
namespace Direct.OrbitTheory
universe u

variable {G X Y : Type u} [Group G] [MulAction G X] [MulAction G Y]

abbrev Orbs (G X : Type u) [Group G] [MulAction G X] := orbitRel.Quotient G X

def cls (G : Type u) [Group G] [MulAction G X] (x : X) : Orbs G X :=
  Quotient.mk (orbitRel G X) x

lemma cls_eq {x y : X} : cls G x = cls G y ↔ ∃ g : G, g • y = x := by
  exact Quotient.eq

@[simp] lemma cls_move (g : G) (x : X) : cls G (g • x) = cls G x :=
  cls_eq.mpr ⟨g, rfl⟩

/-- The possible point stabilizers of an orbit. -/
def profile (o : Orbs G X) : Set (Subgroup G) :=
  {H | ∃ x : X, cls G x = o ∧ stabilizer G x = H}

def multiplicity (X : Type u) [MulAction G X] (H : Subgroup G) : Cardinal.{u} :=
  #{o : Orbs G X // H ∈ profile o}

lemma profile_move {x : X} {y : Y} (e : stabilizer G x = stabilizer G y) :
    profile (cls G x) = profile (cls G y) := by
  ext H
  constructor
  · rintro ⟨x', hx, rfl⟩
    obtain ⟨g, rfl⟩ := cls_eq.mp hx
    refine ⟨g • y, cls_move g y, ?_⟩
    rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj, e]
  · rintro ⟨y', hy, rfl⟩
    obtain ⟨g, rfl⟩ := cls_eq.mp hy
    refine ⟨g • x, cls_move g x, ?_⟩
    rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj, e]

lemma profile_of_shared {o : Orbs G X} {p : Orbs G Y} {H : Subgroup G}
    (ho : H ∈ profile o) (hp : H ∈ profile p) :
    profile o = profile p := by
  obtain ⟨x, rfl, hx⟩ := ho
  obtain ⟨y, rfl, hy⟩ := hp
  exact profile_move (hx.trans hy.symm)

lemma profile_fiber_card (o : Orbs G X) :
    #{a : Orbs G Y // profile a = profile o} = multiplicity Y (stabilizer G o.out) := by
  have h : stabilizer G o.out ∈ profile o := ⟨o.out, o.out_eq, rfl⟩
  apply mk_congr
  apply Equiv.subtypeEquivRight
  exact fun a => ⟨fun e => e.symm ▸ h, fun h' => profile_of_shared h' h⟩

private lemma fiber_equiv {A B I : Type u} (f : A → I) (g : B → I)
    (h : ∀ i, #{a // f a = i} = #{b // g b = i}) :
    ∃ e : A ≃ B, ∀ a, g (e a) = f a := by
  let d := fun i => Classical.choice (Cardinal.eq.mp (h i))
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight d).trans
    (Equiv.sigmaFiberEquiv g)), fun a => (d (f a) ⟨a, rfl⟩).property⟩

lemma quotient_match (h : ∀ H : Subgroup G, multiplicity X H = multiplicity Y H) :
    ∃ e : Orbs G X ≃ Orbs G Y, ∀ a, profile (e a) = profile a := by
  apply fiber_equiv
  intro i
  by_cases hx : ∃ o : Orbs G X, profile o = i
  · obtain ⟨o, rfl⟩ := hx
    rw [profile_fiber_card o, profile_fiber_card o, h]
  by_cases hy : ∃ o : Orbs G Y, profile o = i
  · obtain ⟨o, rfl⟩ := hy
    rw [profile_fiber_card o, profile_fiber_card o, h]
  haveI : IsEmpty {o : Orbs G X // profile o = i} := ⟨fun o => hx ⟨o.val, o.property⟩⟩
  haveI : IsEmpty {o : Orbs G Y // profile o = i} := ⟨fun o => hy ⟨o.val, o.property⟩⟩
  exact mk_congr (Equiv.equivOfIsEmpty _ _)

lemma same_motion {x : X} {y : Y} (h : stabilizer G x = stabilizer G y)
    (g g' : G) : g • x = g' • x ↔ g • y = g' • y := by
  have a : ∀ (Z : Type u) [MulAction G Z] (z : Z),
      g • z = g' • z ↔ g'⁻¹ * g ∈ stabilizer G z := by
    intro Z _ z
    rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
  rw [a X x, a Y y, h]

/-- Matching copies of each transitive type is sufficient to match the actions. -/
theorem match_of_multiplicity (h : ∀ H : Subgroup G, multiplicity X H = multiplicity Y H) :
    ∃ e : X ≃ Y, ∀ (g : G) (x : X), e (g • x) = g • e x := by
  obtain ⟨e, he⟩ := quotient_match h
  have hex : ∀ o : Orbs G X, ∃ y : Y,
      cls G y = e o ∧ stabilizer G o.out = stabilizer G y := by
    intro o
    have ho : stabilizer G o.out ∈ profile (e o) := by
      rw [he]
      exact ⟨o.out, o.out_eq, rfl⟩
    obtain ⟨y, hy, hy'⟩ := ho
    exact ⟨y, hy, hy'.symm⟩
  choose y hy hs using hex
  have move : ∀ x : X, ∃ g : G, g • (cls G x).out = x :=
    fun x => cls_eq.mp (Quotient.out_eq (cls G x)).symm
  choose u hu using move
  let f := fun x => u x • y (cls G x)
  have feq : ∀ (o : Orbs G X) (g : G), f (g • o.out) = g • y o := by
    intro o g
    have eo : cls G (g • o.out) = o := (cls_move g o.out).trans o.out_eq
    have hh := hu (g • o.out)
    rw [eo] at hh
    unfold f
    rw [eo]
    exact (same_motion (hs o) _ _).mp hh
  have fc : ∀ x, cls G (f x) = e (cls G x) := by
    intro x
    rw [show f x = u x • y (cls G x) from rfl, cls_move, hy]
  have inj : Function.Injective f := by
    intro x x' hxx
    have hh := congrArg (cls G) hxx
    rw [fc, fc] at hh
    have eq := e.injective hh
    unfold f at hxx
    rw [eq] at hxx
    have h' := (same_motion (hs (cls G x')) _ _).mpr hxx
    have hu' := hu x
    rw [eq] at hu'
    exact hu'.symm.trans (h'.trans (hu x'))
  have surj : Function.Surjective f := by
    intro b
    obtain ⟨a, ha⟩ := e.surjective (cls G b)
    obtain ⟨g, rfl⟩ := cls_eq.mp ((hy a).trans ha).symm
    exact ⟨g • a.out, feq a g⟩
  refine ⟨Equiv.ofBijective f ⟨inj, surj⟩, ?_⟩
  intro g x
  change f (g • x) = g • f x
  have hm := feq (cls G x) (g * u x)
  rw [mul_smul, hu, mul_smul] at hm
  exact hm


open scoped Pointwise
variable {W : Type u} [MulAction G W]

def fixer (G : Type u) [Group G] [MulAction G W] (F : Set W) : Subgroup G where
  carrier := {g | ∀ w ∈ F, g • w = w}
  one_mem' _ _ := one_smul _ _
  mul_mem' {g h} hg hh w hw := by rw [mul_smul, hh w hw, hg w hw]
  inv_mem' {g} hg w hw := inv_smul_eq_iff.mpr (hg w hw).symm

lemma mem_fixer_iff {g : G} {F : Set W} :
    g ∈ fixer G F ↔ ∀ w ∈ F, g • w = w := Iff.rfl

/-- A cardinal bound for a family of subsets which covers the ambient type. -/
lemma cover_le {A I : Type u} (f : I → Set A) {c : Cardinal.{u}}
    (hcover : ∀ a, ∃ i, a ∈ f i) (hbound : ∀ i, #(f i) ≤ c) :
    #A ≤ #I * c := by
  have he : (⋃ i, f i) = Set.univ := by
    ext a
    exact iff_of_true (Set.mem_iUnion.mpr (hcover a)) (Set.mem_univ a)
  have h := (mk_iUnion_le_sum_mk (f := f)).trans (sum_le_sum _ (fun _ => c) hbound)
  rw [he, mk_univ, sum_const, lift_id, lift_id] at h
  exact h

/-- A finite refinement of each orbit keeps the same infinite orbit count. -/
lemma count_split (K : Subgroup G) (hi : ℵ₀ ≤ #(Orbs G X))
    (hs : ∀ x : X, (cls K '' orbit G x).Finite) :
    #(Orbs K X) = #(Orbs G X) := by
  apply le_antisymm
  · let f := fun o : Orbs G X => cls K '' orbit G o.out
    have hcover : ∀ o : Orbs K X, ∃ i, o ∈ f i := by
      intro o
      refine ⟨cls G o.out, o.out, ?_, o.out_eq⟩
      exact cls_eq.mp (Quotient.out_eq (cls G o.out)).symm
    have hb : ∀ i, #(f i) ≤ ℵ₀ := fun i =>
      (mk_lt_aleph0_iff.mpr (hs i.out)).le
    exact (cover_le f hcover hb).trans_eq (mul_aleph0_eq hi)
  · apply mk_le_of_surjective (f := fun o : Orbs K X => cls G o.out)
    intro o
    refine ⟨cls K o.out, ?_⟩
    exact (orbitRel.quotient_eq_of_quotient_subgroup_eq'
      (Quotient.out_eq (cls K o.out))).trans o.out_eq

def classUnion (U : Set (Orbs G X)) : Set X := cls G ⁻¹' U

@[simp] lemma classUnion_mem (U : Set (Orbs G X)) (x : X) :
    x ∈ classUnion U ↔ cls G x ∈ U := Iff.rfl

lemma classUnion_inj : Function.Injective (@classUnion G X _ _) := by
  intro s t h
  ext o
  obtain ⟨x,rfl⟩ := Quotient.exists_rep o
  exact Set.ext_iff.mp h x

lemma classUnion_fix (U : Set (Orbs G X)) (g : G) : g • classUnion U = classUnion U := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, classUnion_mem, classUnion_mem, cls_move]

lemma classUnion_support (F : Set W) (U : Set (Orbs (fixer G F) X)) :
    Supports G F (classUnion U) :=
  fun g hg => classUnion_fix U (⟨g,hg⟩ : fixer G F)

/-- Unions of orbits are exactly the subsets supported by the fixed vertex set. -/
lemma count_fixed (F : Set W) (hf : F.Finite) :
    #{s : SPow G W X // Supports G F s} = 2 ^ #(Orbs (fixer G F) X) := by
  let f : Set (Orbs (fixer G F) X) → {s : SPow G W X // Supports G F s} :=
    fun U => ⟨⟨classUnion U,F,hf,classUnion_support F U⟩,
      fun g hg => Subtype.ext (classUnion_support F U g hg)⟩
  have inj : Function.Injective f := fun _ _ h =>
    classUnion_inj (congrArg (fun s : {s : SPow G W X // Supports G F s} => s.val.val) h)
  have surj : Function.Surjective f := by
    intro s
    refine ⟨cls (fixer G F) '' s.val.val, Subtype.ext (Subtype.ext ?_)⟩
    change classUnion _ = _
    ext x
    rw [classUnion_mem]
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨g, rfl⟩ := cls_eq.mp he.symm
      change g.val • y ∈ s.val.val
      have hv : (g.val • s.val).val = s.val.val := congrArg Subtype.val (s.property _ g.property)
      rw [← hv]
      exact Set.smul_mem_smul_set hy
    · exact fun h => ⟨x,h,rfl⟩
  rw [← mk_set]
  exact mk_congr (Equiv.ofBijective f ⟨inj,surj⟩).symm


/-- Orbits realizing a stabilizer with prescribed support meet the corresponding
    fixed-point set. Distinct orbits have disjoint sets of such representatives. -/
lemma mult_le {F : Set W} {H : Subgroup G} (hs : fixer G F ≤ H) :
    multiplicity X H ≤ #{x : X // Supports G F x} := by
  have hrep : ∀ o : {o : Orbs G X // H ∈ profile o},
      ∃ x : {x : X // Supports G F x}, cls G x.val = o.val := by
    intro o
    obtain ⟨x,hx,hH⟩ := o.property
    rw [← hH] at hs
    exact ⟨⟨x, fun g hg => hs (show g ∈ fixer G F from hg)⟩, hx⟩
  choose a ha using hrep
  exact mk_le_of_injective (f := a) fun o p h => Subtype.ext
    ((ha o).symm.trans ((congrArg (fun x => cls G x.val) h).trans (ha p)))

private lemma union_fix_equiv (x : X) (s : Set X) (hs : s ⊆ orbit G x)
    (U V : Set (Orbs G X)) (hu : cls G x ∉ U) (hv : cls G x ∉ V) (g : G) :
    g • (s ∪ classUnion U) = s ∪ classUnion V ↔ g • s = s ∧ U = V := by
  have hg : g • (s ∪ classUnion U) = g • s ∪ classUnion U := by
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_union, Set.mem_union,
      Set.mem_smul_set_iff_inv_smul_mem, classUnion_mem, cls_move, classUnion_mem]
  have hg' : g • s ⊆ orbit G x := by
    rintro z ⟨y, hy, rfl⟩
    exact mem_orbit_of_mem_orbit g (hs hy)
  rw [hg]
  constructor
  · intro h
    constructor
    · ext z
      by_cases hz : z ∈ orbit G x
      · have he : cls G z = cls G x := cls_eq.mpr hz
        simpa only [Set.mem_union, classUnion_mem, he, hu, hv, or_false] using Set.ext_iff.mp h z
      · exact iff_of_false (fun h => hz (hg' h)) (fun h => hz (hs h))
    · apply classUnion_inj
      ext z
      by_cases hz : z ∈ orbit G x
      · rw [classUnion_mem, classUnion_mem, cls_eq.mpr hz]
        exact iff_of_false hu hv
      · have u : z ∉ g • s := fun h => hz (hg' h)
        have v : z ∉ s := fun h => hz (hs h)
        simpa only [Set.mem_union, u, v, false_or] using Set.ext_iff.mp h z
  · rintro ⟨he,rfl⟩
    rw [he]

/-- Padding a supported subset of a single orbit by arbitrary unions of other
orbits produces a distinct orbit per padding and preserves the stabilizer. -/
theorem mult_ge (hi : ℵ₀ ≤ #(Orbs G X)) (x : X) (s : SPow G W X)
    (hs : s.val ⊆ orbit G x) :
    2 ^ #(Orbs G X) ≤ multiplicity (SPow G W X) (stabilizer G s) := by
  let D := ({cls G x} : Set (Orbs G X))ᶜ
  haveI : Infinite (Orbs G X) := aleph0_le_mk_iff.mp hi
  have hd : #D = #(Orbs G X) := mk_compl_of_infinite _ (by
    rw [mk_singleton]; exact one_lt_aleph0.trans_le hi)
  let U := fun A : Set D => Subtype.val '' A
  have hu : ∀ A, cls G x ∉ U A := by
    rintro A ⟨p, _, hp⟩
    exact p.property hp
  have eqU : Function.Injective U := by
    intro A B e
    exact Set.image_injective.mpr Subtype.val_injective e
  have hsu : ∀ A, HasSupport G W (s.val ∪ classUnion (U A)) := by
    obtain ⟨F,hF,h⟩ := s.property
    intro A
    refine ⟨F,hF,fun g hg => ?_⟩
    exact (union_fix_equiv x s.val hs _ _ (hu A) (hu A) g).mpr ⟨h g hg,rfl⟩
  let pad : Set D → SPow G W X := fun A => ⟨_,hsu A⟩
  have hp : ∀ A, stabilizer G (pad A) = stabilizer G s := by
    intro A
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← Subtype.val_inj, ← Subtype.val_inj
      (a := g • s) (b := s)]
    exact (union_fix_equiv x s.val hs _ _ (hu A) (hu A) g).trans (and_iff_left rfl)
  let f : Set D → {o : Orbs G (SPow G W X) // stabilizer G s ∈ profile o} :=
    fun A => ⟨cls G (pad A), pad A, rfl, hp A⟩
  rw [← hd, ← mk_set]
  apply mk_le_of_injective (f := f)
  intro A B h
  obtain ⟨g,hg⟩ := cls_eq.mp (show cls G (pad A) = cls G (pad B) from congrArg Subtype.val h)
  exact eqU ((union_fix_equiv x s.val hs _ _ (hu B) (hu A) g).mp (congrArg Subtype.val hg)).2.symm


variable {C : Type u} {colour : W → C} {edge : W → W → Prop}
  {allow : C → C → Prop} (L : GraphLaws G W C colour edge allow)

private def cross (edge : W → W → Prop) (S F : Set W) (g : G) :
    S → F → Prop × Prop := fun x y => (g • x.val = y.val, edge (g • x.val) y.val)

include L
/-- Two translated finite supports having the same incidences and intersections
with F differ by a group element fixing F pointwise. -/
private theorem move_cross (S F : Set W) (hs : S.Finite) (hf : F.Finite)
    (g h : G) (he : cross edge S F g = cross edge S F h) :
    ∃ k : fixer G F, ∀ w ∈ S, k.val • (g • w) = h • w := by
  classical
  have pair : ∀ w ∈ S, ∀ v ∈ F, (g • w = v ↔ h • w = v) ∧
      (edge (g • w) v ↔ edge (h • w) v) := by
    intro w hw v hv
    have e := Prod.mk.inj (congrFun (congrFun he ⟨w,hw⟩) ⟨v,hv⟩)
    exact ⟨iff_of_eq e.1, iff_of_eq e.2⟩
  let f : W → W := fun z => if z ∈ F then z else h • (g⁻¹ • z)
  have fx : ∀ z ∈ F, f z = z := fun z hz => if_pos hz
  have fg : ∀ w ∈ S, f (g • w) = h • w := by
    intro w hw
    by_cases hv : g • w ∈ F
    · rw [fx _ hv]
      exact ((pair w hw _ hv).1.mp rfl).symm
    · simp only [f, if_neg hv, inv_smul_smul]
  have ih : Set.InjOn f (F ∪ (g • S)) := by
    rintro _ (hv | ⟨v,hv,rfl⟩) _ (hw | ⟨w,hw,rfl⟩) e
    · rwa [fx _ hv, fx _ hw] at e
    · rw [fx _ hv, fg _ hw] at e
      exact ((pair w hw _ hv).1.mpr e.symm).symm
    · rw [fg _ hv, fx _ hw] at e
      exact (pair v hv _ hw).1.mpr e
    · rw [fg _ hv, fg _ hw, smul_left_cancel_iff] at e
      rw [e]
  have ch : ∀ z ∈ F ∪ (g • S), colour (f z) = colour z := by
    rintro _ (hv | ⟨v,hv,rfl⟩)
    · rw [fx _ hv]
    · rw [fg _ hv, L.colour_smul, L.colour_smul]
  have eh : ∀ x ∈ F ∪ (g • S), ∀ y ∈ F ∪ (g • S), edge (f x) (f y) ↔ edge x y := by
    rintro _ (hv | ⟨v,hv,rfl⟩) _ (hw | ⟨w,hw,rfl⟩)
    · rw [fx _ hv, fx _ hw]
    · rw [fx _ hv, fg _ hw]
      exact ⟨fun e => L.symm ((pair w hw _ hv).2.mpr (L.symm e)),
        fun e => L.symm ((pair w hw _ hv).2.mp (L.symm e))⟩
    · rw [fg _ hv, fx _ hw]
      exact (pair v hv _ hw).2.symm
    · rw [fg _ hv, fg _ hw, L.edge_smul, L.edge_smul]
  obtain ⟨k,hk⟩ := L.extend f _ (hf.union (hs.image (fun w => g • w))) ih ch eh
  refine ⟨⟨k, fun z hz => (hk z (Or.inl hz)).trans (fx z hz)⟩, fun w hw => ?_⟩
  exact (hk _ (Or.inr (Set.smul_mem_smul_set hw))).trans (fg w hw)

theorem finite_split (F : Set W) (hf : F.Finite) (x : X)
    (hx : HasSupport G W x) : (cls (fixer G F) '' orbit G x).Finite := by
  obtain ⟨S,hS,hs⟩ := hx
  classical
  letI := hS.fintype
  letI := hf.fintype
  let A := cls (fixer G F) '' orbit G x
  have gen : ∀ a : A, ∃ g : G, cls (fixer G F) (g • x) = a.val := by
    intro a
    obtain ⟨_,⟨g,rfl⟩,hp⟩ := a.property
    exact ⟨g, hp⟩
  choose u hu using gen
  apply Finite.of_injective (fun a => cross edge S F (u a))
  intro a b e
  obtain ⟨k,hk⟩ := move_cross L S F hS hf (u a) (u b) e
  apply Subtype.ext
  rw [← hu, ← hu]
  symm
  apply cls_eq.mpr
  refine ⟨k, ?_⟩
  change k.val • (u a • x) = _
  rw [← mul_smul]
  exact hs.agree (fun w hw => (mul_smul _ _ _).trans (hk w hw))

theorem fixed_count (hi : ℵ₀ ≤ #(Orbs G X)) (hs : ∀ x : X, HasSupport G W x)
    (F : Set W) (hf : F.Finite) :
    #{s : SPow G W X // Supports G F s} = 2 ^ #(Orbs G X) := by
  rw [count_fixed F hf, count_split _ hi (fun x => finite_split L F hf x (hs x))]

theorem count_spow (hi : ℵ₀ ≤ #(Orbs G X)) (hs : ∀ x : X, HasSupport G W x)
    (hw : ℵ₀ ≤ #W) : #(SPow G W X) ≤ #W * 2 ^ #(Orbs G X) := by
  classical
  haveI := aleph0_le_mk_iff.mp hw
  let f := fun F : Finset W => {s : SPow G W X | Supports G (F : Set W) s}
  have hc : ∀ s, ∃ F, s ∈ f F := by
    intro s
    obtain ⟨F,hF,h⟩ := spow_support s
    exact ⟨hF.toFinset, show Supports G (↑hF.toFinset : Set W) s by
      rwa [hF.coe_toFinset]⟩
  have h := cover_le f hc (fun F => (fixed_count L hi hs _ F.finite_toSet).le)
  rwa [mk_finset_of_infinite] at h


variable {B : Set W} {P : Set C}

/-- Exact stabilizers from one orbit of tests. -/
def Realizes (G : Type u) {W : Type u} [Group G] [MulAction G W]
    (B : Set W) (X : Type u) [MulAction G X] : Prop :=
  ∀ H : Subgroup G,
    (∃ F : Set W, F.Finite ∧ F ⊆ B ∧ (∀ g : G, (∀ w ∈ F, g • w = w) → g ∈ H)) →
    ∃ (x : X) (s : SPow G W X), s.val ⊆ orbit G x ∧ stabilizer G s = H

theorem multiplicity_eq (hi : ℵ₀ ≤ #(Orbs G X)) (hs : ∀ x : X, HasSupport G W x)
    (hr : Realizes G B X) (H : Subgroup G)
    (hH : ∃ F : Set W, F.Finite ∧ F ⊆ B ∧ (∀ g : G, (∀ w ∈ F, g • w = w) → g ∈ H)) :
    multiplicity (SPow G W X) H = 2 ^ #(Orbs G X) := by
  apply le_antisymm
  · obtain ⟨F,hF,_,hs'⟩ := hH
    rw [← fixed_count L hi hs F hF]
    exact mult_le (fun g hg => hs' g hg)
  · obtain ⟨x,s,h,h'⟩ := hr H hH
    rw [← h']
    exact mult_ge hi x s h

omit L in
theorem multiplicity_zero (hc : Locality.Covered G B X)
    (H : Subgroup G)
    (hH : ¬ ∃ F : Set W, F.Finite ∧ F ⊆ B ∧ (∀ g : G, (∀ w ∈ F, g • w = w) → g ∈ H)) :
    multiplicity X H = 0 := by
  apply mk_eq_zero_iff.mpr
  constructor
  rintro ⟨o,x,_,rfl⟩
  obtain ⟨F,hF,hB,hx⟩ := hc x
  exact hH ⟨F,hF,hB,fun g hg => hx g hg⟩

/-- The matching criterion, with the finite support ball shared in the hypotheses. -/
theorem match_spow (hi : ℵ₀ ≤ #(Orbs G X)) (he : #(Orbs G X) = #(Orbs G Y))
    (hs : ∀ x : X, HasSupport G W x) (hs' : ∀ y : Y, HasSupport G W y)
    (hc : Locality.Covered G B (SPow G W X)) (hc' : Locality.Covered G B (SPow G W Y))
    (hr : Realizes G B X) (hr' : Realizes G B Y) :
    ∃ e : SPow G W X ≃ SPow G W Y, ∀ (g : G) x, e (g • x) = g • e x := by
  apply match_of_multiplicity
  intro H
  by_cases h : ∃ F : Set W, F.Finite ∧ F ⊆ B ∧ (∀ g : G, (∀ w ∈ F, g • w = w) → g ∈ H)
  · rw [multiplicity_eq L hi hs hr H h, multiplicity_eq L (hi.trans_eq he) hs' hr' H h, he]
  · rw [multiplicity_zero hc H h, multiplicity_zero hc' H h]

theorem colour_eq_orbit {x y : W} : colour x = colour y ↔ ∃ g : G, g • x = y := by
  constructor
  · intro he
    obtain ⟨g,hg⟩ := L.extend (fun _ => y) {x} (Set.finite_singleton x)
      (by rintro a ha b hb _; exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)
      (by rintro _ rfl'; rw [Set.mem_singleton_iff] at rfl'; subst_vars; exact he.symm)
      (by rintro a ha b hb; rw [Set.mem_singleton_iff] at ha hb; subst_vars
          exact iff_of_false (L.irrefl _) (L.irrefl _))
    exact ⟨g,hg x rfl⟩
  · rintro ⟨g,rfl⟩
    exact (L.colour_smul g x).symm

private theorem colour_reps (hb : B = colour ⁻¹' P) :
    ∃ f : P → B, ∀ p : P, colour (f p).val = p.val := by
  have h : ∀ p : P, ∃ x : B, colour x.val = p.val := by
    intro p
    obtain ⟨x,_,e,_⟩ := L.fresh ∅ Set.finite_empty p.val (fun _ => False)
    exact ⟨⟨x, by rw [hb, Set.mem_preimage,e]; exact p.property⟩,e⟩
  exact Classical.axiomOfChoice h

theorem base_count (hb : B = colour ⁻¹' P) [MulAction G B]
    (hact : ∀ (g : G) (x : B), (g • x).val = g • x.val) : #(Orbs G B) = #P := by
  obtain ⟨f,hf⟩ := colour_reps L hb
  symm
  apply mk_congr
  apply Equiv.ofBijective (fun p => cls G (f p))
  constructor
  · intro p q h
    obtain ⟨g,hg⟩ := cls_eq.mp h
    apply Subtype.ext
    rw [← hf, ← hf q, ← hg, hact, L.colour_smul]
  · intro o
    obtain ⟨x,rfl⟩ := Quotient.exists_rep o
    let p : P := ⟨colour x.val, by
      have h := x.property
      simpa only [hb, Set.mem_preimage] using h⟩
    obtain ⟨g,hg⟩ := (colour_eq_orbit L).mp (hf p).symm
    exact ⟨p, cls_eq.mpr ⟨g, Subtype.ext ((hact g x).trans hg)⟩⟩


/-- Labelled finite diagrams. Positions record distinct tuple entries. -/
private abbrev Diagram (P : Set C) :=
  (n : ℕ) × (Fin n → P) × (Fin n → Fin n → Prop)

omit L in
private theorem diagram_bound (hp : ℵ₀ ≤ #P) : #(Diagram P) ≤ #P := by
  let T := fun n : ℕ => (Fin n → P) × (Fin n → Fin n → Prop)
  have h : ∀ n, #(T n) ≤ #P := by
    intro n
    have hn : #(Fin n → P) ≤ #P := by
      rw [mk_arrow, lift_uzero, mk_fin, lift_natCast, power_natCast]
      exact power_nat_le hp
    have hf : #(Fin n → Fin n → Prop) ≤ ℵ₀ := mk_le_aleph0
    unfold T
    rw [mk_prod, lift_uzero]
    have hu : Cardinal.lift.{u} #(Fin n → Fin n → Prop) ≤ ℵ₀ := by
      simpa only [lift_aleph0] using (Cardinal.lift_le.{u}.mpr hf)
    exact (mul_le_mul' hn hu).trans_eq (mul_aleph0_eq hp)
  change #(Σ n : ℕ, T n) ≤ #P
  rw [mk_sigma]
  apply (sum_le_sum _ (fun _ => #P) h).trans
  rw [sum_const, mk_nat, lift_aleph0, lift_uzero, aleph0_mul_eq hp]

private def Presents (colour : W → C) (edge : W → W → Prop) (d : Diagram P) (F : Set W) :=
  ∃ v : Fin d.1 → W, Function.Injective v ∧ Set.range v = F ∧
    (∀ i, colour (v i) = (d.2.1 i).val) ∧ (∀ i j, edge (v i) (v j) ↔ d.2.2 i j)

omit L in
private lemma diagram_exists (hb : B = colour ⁻¹' P) (edge : W → W → Prop)
    {F : Set W} (hf : F.Finite) (hfB : F ⊆ B) :
    ∃ d : Diagram P, Presents colour edge d F := by
  haveI := hf.to_subtype
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin F
  let v := fun i => (e.symm i).val
  have hmem : ∀ i, colour (v i) ∈ P := by
    intro i
    rw [hb] at hfB
    exact hfB (e.symm i).property
  refine ⟨⟨n,(fun i => ⟨_,hmem i⟩),fun i j => edge (v i) (v j)⟩,
    v, Subtype.val_injective.comp e.symm.injective, ?_,fun _ => rfl, fun _ _ => Iff.rfl⟩
  apply Set.ext
  intro x
  constructor
  · rintro ⟨i,rfl⟩
    exact (e.symm i).property
  · intro hx
    exact ⟨e ⟨x,hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)⟩

private lemma diagram_motion {d : Diagram P} {S T : Set W}
    (hS : Presents colour edge d S) (hT : Presents colour edge d T) :
    ∃ g : G, g • S = T := by
  obtain ⟨v,hi,rfl,hc,he⟩ := hS
  obtain ⟨w,_,rfl,hw,hd⟩ := hT
  let f := Function.extend v w id
  have eq : ∀ i, f (v i) = w i := hi.extend_apply w id
  obtain ⟨g,hg⟩ := L.extend f _ (Set.finite_range v)
    (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h; rw [eq,eq] at h; exact congrArg v (‹Function.Injective w› h))
    (by rintro _ ⟨i,rfl⟩; rw [eq,hw,hc])
    (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; rw [eq,eq,hd,he])
  have hv : ∀ i, g • v i = w i := fun i => (hg _ (Set.mem_range_self i)).trans (eq i)
  refine ⟨g,Set.ext (fun x => ?_)⟩
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(hv i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨v i,Set.mem_range_self i,hv i⟩


private theorem orbit_upper (hb : B = colour ⁻¹' P) (hi : ℵ₀ ≤ #(Orbs G X))
    (hs : ∀ x : X, HasSupport G W x) (hp : ℵ₀ ≤ #P)
    (hc : Locality.Covered G B (SPow G W X)) :
    #(Orbs G (SPow G W X)) ≤ max (2 ^ #(Orbs G X)) #P := by
  let D := {d : Diagram P // ∃ S, Presents colour edge d S}
  have ex : ∀ d : D, ∃ S, Presents colour edge d.val S := fun d => d.property
  choose F hF using ex
  let fixed := fun d : D => {s : SPow G W X | Supports G (F d) s}
  let q := fun d => cls G '' fixed d
  have hcov : ∀ o : Orbs G (SPow G W X), ∃ d, o ∈ q d := by
    intro o
    obtain ⟨s,rfl⟩ := Quotient.exists_rep o
    obtain ⟨A,hA,hAB,ha⟩ := hc s
    obtain ⟨d,hd⟩ := diagram_exists hb edge hA hAB
    let b : D := ⟨d,A,hd⟩
    obtain ⟨g,hg⟩ := diagram_motion L hd (hF b)
    exact ⟨b, g • s, show Supports G (F b) (g • s) from hg ▸ ha.smul g, cls_move _ _⟩
  have hbound : ∀ d, #(q d) ≤ 2 ^ #(Orbs G X) := by
    intro d
    obtain ⟨v,_,e,_,_⟩ := hF d
    have hf : (F d).Finite := e ▸ Set.finite_range v
    exact mk_image_le.trans_eq (fixed_count L hi hs (F d) hf)
  have hd : #D ≤ #P := (mk_subtype_le _).trans (diagram_bound hp)
  have hj : ℵ₀ ≤ 2 ^ #(Orbs G X) := hi.trans (cantor _).le
  apply (cover_le q hcov hbound).trans
  rw [mul_comm]
  exact (mul_le_mul' le_rfl hd).trans_eq (mul_eq_max hj hp)

omit L in
private theorem orbit_power_lower : 2 ^ #(Orbs G X) ≤ #(Orbs G (SPow G W X)) := by
  let a : Set (Orbs G X) → SPow G W X := fun U =>
    ⟨classUnion U, ∅, Set.finite_empty, fun g _ => classUnion_fix U g⟩
  rw [← mk_set]
  apply mk_le_of_injective (f := fun U => cls G (a U))
  intro U V eq
  obtain ⟨g,h⟩ := cls_eq.mp eq
  exact classUnion_inj ((congrArg Subtype.val h).symm.trans (classUnion_fix V g))

/-- The exact orbit count at a supported successor rank. -/
theorem recurrence (hb : B = colour ⁻¹' P) (hi : ℵ₀ ≤ #(Orbs G X))
    (hs : ∀ x : X, HasSupport G W x) (hp : ℵ₀ ≤ #P)
    (hc : Locality.Covered G B (SPow G W X))
    (f : B → SPow G W X) (hinj : Function.Injective f)
    (hact : ∀ (g : G) (x y : B), y.val = g • x.val → f y = g • f x) :
    #(Orbs G (SPow G W X)) = max (2 ^ #(Orbs G X)) #P := by
  refine le_antisymm (orbit_upper L hb hi hs hp hc) (max_le orbit_power_lower ?_)
  obtain ⟨w,hw⟩ := colour_reps L hb
  apply mk_le_of_injective (f := fun p => cls G (f (w p)))
  intro p q h
  obtain ⟨g,hg⟩ := cls_eq.mp h
  let z : B := ⟨g • (w q).val, by simpa only [hb, Set.mem_preimage, L.colour_smul, hw] using q.property⟩
  have he : w p = z := hinj (hg.symm.trans (hact g (w q) z rfl).symm)
  apply Subtype.ext
  rw [← hw p, he, ← hw q]
  exact L.colour_smul _ _

end Direct.OrbitTheory

