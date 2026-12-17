import Direct.Support
import Direct.GraphLaws
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
Support bounds and locality for supported powers. A vertex map is a total
function, but all its properties are required only on the indicated balls.
This allows shifts between tails that have no global inverse.
-/

noncomputable section
open scoped Pointwise

namespace Direct.Locality
universe u

variable (G : Type u) {W X Y : Type u} [Group G] [MulAction G W]
  [MulAction G X] [MulAction G Y]

/-- Every object has a finite support inside the indicated ball. -/
def Covered (B : Set W) (X : Type u) [MulAction G X] : Prop :=
  ∀ x : X, ∃ F : Set W, F.Finite ∧ F ⊆ B ∧ Supports G F x

/-- The local transport identity (1). -/
def Along (B : Set W) (τ : W → W) (π : X ≃ Y) : Prop :=
  ∀ (x : X) (F : Set W), F.Finite → F ⊆ B → Supports G F x →
    ∀ g h : G, (∀ w ∈ F, h • τ w = τ (g • w)) → h • π x = π (g • x)

/-- Extension of the identity on an old support and a specified motion on
    test vertices. B is the old ball and C the new one. -/
def Separate (B C : Set W) : Prop :=
  ∀ (F T : Set W), F.Finite → T.Finite → T ⊆ B →
    ∀ g : G, (∀ w ∈ F ∩ C, g • w = w) →
      ∃ h : G, (∀ w ∈ F, h • w = w) ∧ ∀ w ∈ T, h • w = g • w

/-- Joint finite extension at two consecutive ranks. The first part
    prescribes g on the new support, the second tracks h on the old one. -/
def Joint (B C : Set W) (τ : W → W) : Prop :=
  ∀ (F T : Set W), F.Finite → F ⊆ C → T.Finite → T ⊆ B →
    ∀ g h : G, (∀ w ∈ F, h • τ w = τ (g • w)) →
      ∃ g' : G, (∀ w ∈ F, g' • w = g • w) ∧
        ∀ w ∈ T, h • τ w = τ (g' • w)

/-- Finite extension of forward conjugation at a single ball. -/
def Forward (B : Set W) (τ : W → W) : Prop :=
  ∀ (F : Set W), F.Finite → F ⊆ B →
    ∀ g : G, ∃ h : G, ∀ w ∈ F, h • τ w = τ (g • w)

variable {G} {B C B' C' : Set W} {τ υ : W → W} {π : X ≃ Y}

lemma agree {F : Set W} {x : X} (a : Supports G F x) (g h : G)
    (e : ∀ w ∈ F, g • w = h • w) : g • x = h • x := by
  have s := a (h⁻¹ * g) (by
    intro w hw
    rw [mul_smul, e w hw, inv_smul_smul])
  rw [mul_smul] at s
  exact inv_smul_eq_iff.mp s

/-- Page 3. The auxiliary group element may depend on the test point. -/
lemma support_bound (base : Covered G B X) (sep : Separate G B C)
    {F : Set W} (fin : F.Finite) {A : Set X} (s : Supports G F A) :
    Supports G (F ∩ C) A := by
  intro g hg
  apply Set.ext
  intro y
  obtain ⟨z, rfl⟩ : ∃ z : X, g • z = y := ⟨g⁻¹ • y, smul_inv_smul _ _⟩
  obtain ⟨T, tfin, tb, tz⟩ := base z
  obtain ⟨h, hf, he⟩ := sep F T fin tfin tb g hg
  have eq := agree tz h g he
  rw [Set.smul_mem_smul_set_iff, ← eq]
  exact (Set.smul_mem_smul_set_iff (a := h) (x := z) (s := A)).symm.trans
    (by rw [s h hf])

lemma covered_step (base : Covered G B X) (sep : Separate G B C) :
    Covered G C (SPow G W X) := by
  intro A
  obtain ⟨F, fin, s⟩ := A.property
  refine ⟨F ∩ C, fin.inter_of_left C, Set.inter_subset_right, ?_⟩
  intro g hg
  apply Subtype.ext
  exact support_bound base sep fin s g hg

/-- For a given support we can compare two images without yet needing
    to know that the direct image is supported. -/
lemma image_eq (base : Covered G B X) (a : Along G B τ π) (j : Joint G B C τ)
    {F : Set W} (fin : F.Finite) (fc : F ⊆ C) {A : Set X} (s : Supports G F A)
    (g h : G) (e : ∀ w ∈ F, h • τ w = τ (g • w)) :
    h • (π '' A) = π '' (g • A) := by
  apply Set.ext
  intro y
  obtain ⟨z, rfl⟩ : ∃ z : X, h • π z = y :=
    ⟨π.symm (h⁻¹ • y), by rw [π.apply_symm_apply, smul_inv_smul]⟩
  obtain ⟨T, tfin, tb, tz⟩ := base z
  obtain ⟨g', gf, gt⟩ := j F T fin fc tfin tb g h e
  have eq := agree s g' g gf
  have az := a z T tfin tb tz g' h gt
  rw [Set.smul_mem_smul_set_iff, π.injective.mem_set_image, az,
    π.injective.mem_set_image, ← eq, Set.smul_mem_smul_set_iff]

lemma image_supported (base : Covered G B X) (sep : Separate G B C)
    (a : Along G B τ π) (j : Joint G B C τ) (A : SPow G W X) :
    HasSupport G W (π '' A.val) := by
  obtain ⟨F, fin, s⟩ := A.property
  have t := support_bound base sep fin s
  refine ⟨τ '' (F ∩ C), (fin.inter_of_left C).image τ, ?_⟩
  intro h hh
  have e : ∀ w ∈ F ∩ C, h • τ w = τ ((1 : G) • w) := by
    intro w hw
    rw [one_smul]
    exact hh _ (Set.mem_image_of_mem τ hw)
  simpa only [one_smul] using
    image_eq base a j (fin.inter_of_left C) Set.inter_subset_right t 1 h e

/-- Data used in each direction of the induction. -/
structure Step (G : Type u) {W X Y : Type u} [Group G] [MulAction G W]
    [MulAction G X] [MulAction G Y] (B C : Set W) (τ : W → W) (π : X ≃ Y) : Prop where
  base : Covered G B X
  sep : Separate G B C
  along : Along G B τ π
  joint : Joint G B C τ

def lift (p : Step G B C τ π) (q : Step G B' C' υ π.symm) :
    SPow G W X ≃ SPow G W Y where
  toFun A := ⟨π '' A.val, image_supported p.base p.sep p.along p.joint A⟩
  invFun A := ⟨π.symm '' A.val, image_supported q.base q.sep q.along q.joint A⟩
  left_inv A := Subtype.ext (π.symm.image_symm_image A.val)
  right_inv A := Subtype.ext (π.image_symm_image A.val)

lemma lift_mem (p : Step G B C τ π) (q : Step G B' C' υ π.symm) (x : X)
    (A : SPow G W X) : π x ∈ (lift p q A).val ↔ x ∈ A.val :=
  π.injective.mem_set_image

lemma lift_along (p : Step G B C τ π) (q : Step G B' C' υ π.symm) :
    Along G C τ (lift p q) := by
  intro A F fin fc s g h e
  apply Subtype.ext
  have s' : Supports G F A.val := fun k hk => congrArg Subtype.val (s k hk)
  exact image_eq p.base p.along p.joint fin fc s' g h e

lemma lift_along_symm (p : Step G B C τ π) (q : Step G B' C' υ π.symm) :
    Along G C' υ (lift p q).symm :=
  lift_along q p

/-- A support is carried to a support of the direct image. -/
lemma support_image (a : Along G B τ π) {x : X} {F : Set W} (fin : F.Finite)
    (fb : F ⊆ B) (s : Supports G F x) : Supports G (τ '' F) (π x) := by
  intro h hh
  have e : ∀ w ∈ F, h • τ w = τ ((1 : G) • w) := by
    intro w hw
    rw [one_smul]
    exact hh _ (Set.mem_image_of_mem τ hw)
  simpa only [one_smul] using a x F fin fb s 1 h e

/-- Page 10. A single finite approximation to the forward conjugate
    on the union of both supports suffices. -/
theorem conjugate {X' Y' : Type u} [MulAction G X'] [MulAction G Y']
    {Q : X' ≃ Y'} {α : Y ≃ Y'} (src : Covered G B X) (src' : Covered G B X')
    (p : Along G B τ π) (q : Along G B τ Q) (forward : Forward G B τ)
    (equiv : ∀ (g : G) (y : Y), α (g • y) = g • α y)
    (g : G) (z : X) :
    (π.trans (α.trans Q.symm)) (g • z) = g • (π.trans (α.trans Q.symm)) z := by
  let γ := π.trans (α.trans Q.symm)
  obtain ⟨F, fin, fb, fz⟩ := src z
  obtain ⟨T, tfin, tb, tg⟩ := src' (γ z)
  obtain ⟨h, hg⟩ := forward (F ∪ T) (fin.union tfin) (Set.union_subset fb tb) g
  have pz := p z F fin fb fz g h (fun w hw => hg w (Or.inl hw))
  have qz := q (γ z) T tfin tb tg g h (fun w hw => hg w (Or.inr hw))
  have comp (x : X) : Q (γ x) = α (π x) := Q.apply_symm_apply _
  change γ (g • z) = g • γ z
  apply Q.injective
  rw [← qz, comp, comp, ← pz, equiv]


section Graph
variable {D : Type u} {colour : W → D} {edge : W → W → Prop} {allow : D → D → Prop}
    (L : GraphLaws G W D colour edge allow)

include L in
/-- A finite support of a vertex necessarily contains it. Duplicate the
    vertex over the putative support, then extend the resulting partial map. -/
lemma vertex_mem {F : Set W} (fin : F.Finite) {x : W} (s : Supports G F x) :
    x ∈ F := by
  classical
  by_contra xn
  obtain ⟨z, zn, zc, ze⟩ := L.fresh (insert x F) (fin.insert x) (colour x) (edge x)
  have zx : z ≠ x := fun e => zn (e.symm ▸ Set.mem_insert x F)
  have off : z ∉ F := fun hz => zn (Set.mem_insert_of_mem _ hz)
  have zz (y : W) (hy : y ∈ F) : edge z y ↔ edge x y := by
    rw [ze y (Set.mem_insert_of_mem _ hy)]
    exact ⟨And.right, fun hy' => ⟨L.allowed _ _ hy', hy'⟩⟩
  let f : W → W := fun w => if w = x then z else w
  have fx : f x = z := if_pos rfl
  have ff (w : W) (hw : w ∈ F) : f w = w := by
    exact if_neg (fun (e : w = x) => xn (e ▸ hw))
  obtain ⟨g, hg⟩ : ∃ g : G, ∀ w ∈ insert x F, g • w = f w := by
    apply L.extend f _ (fin.insert x)
    · rintro a (rfl|ha) b (rfl|hb) e
      · rfl
      · rw [fx, ff b hb] at e
        exact (off (e.symm ▸ hb)).elim
      · rw [ff a ha, fx] at e
        exact (off (e ▸ ha)).elim
      · rwa [ff a ha, ff b hb] at e
    · rintro a (rfl|ha)
      · rw [fx, zc]
      · rw [ff a ha]
    · rintro a (rfl|ha) b (rfl|hb)
      · exact iff_of_false (L.irrefl _) (L.irrefl _)
      · rw [fx, ff b hb]
        exact zz b hb
      · rw [ff a ha, fx]
        exact ⟨fun h => L.symm ((zz _ ha).mp (L.symm h)),
          fun h => L.symm ((zz _ ha).mpr (L.symm h))⟩
      · rw [ff a ha, ff b hb]
  have hfix := s g (fun w hw => (hg w (Set.mem_insert_of_mem _ hw)).trans (ff w hw))
  exact zx (((hg x (Set.mem_insert _ _)).trans fx).symm.trans hfix)

include L in
/-- A test vertex in B cannot be adjacent to a vertex outside C. This
    is enough to glue two finite restrictions of automorphisms. -/
lemma separate_of_graph (bc : B ⊆ C)
    (stable : ∀ g : G, ∀ x ∈ B, g • x ∈ B)
    (radius : ∀ x ∈ B, ∀ y, edge x y → y ∈ C) : Separate G B C := by
  classical
  intro F T ffin tfin tb g hg
  let f : W → W := fun x => if x ∈ B then g • x else x
  have yes (x) (hx : x ∈ B) : f x = g • x := if_pos hx
  have no (x) (hx : x ∉ B) : f x = x := if_neg hx
  have cross (x) (hx : x ∈ B) (y) (hy : y ∉ B) (hy' : y ∈ F ∪ T) :
      edge (f x) (f y) ↔ edge x y := by
    rw [yes _ hx, no _ hy]
    have yf : y ∈ F := hy'.resolve_right (fun ht => hy (tb ht))
    by_cases yc : y ∈ C
    · have h := L.edge_smul g x y
      rw [hg y ⟨yf, yc⟩] at h
      exact h
    · exact iff_of_false (fun h => yc (radius _ (stable g x hx) y h))
        (fun h => yc (radius _ hx y h))
  obtain ⟨h, hh⟩ : ∃ h : G, ∀ w ∈ F ∪ T, h • w = f w := by
    apply L.extend f _ (ffin.union tfin)
    · intro x _ y _ e
      by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
      · rw [yes _ hx, yes _ hy] at e
        exact smul_left_cancel g e
      · rw [yes _ hx, no _ hy] at e
        exact (hy (e ▸ stable g x hx)).elim
      · rw [no _ hx, yes _ hy] at e
        exact (hx (e.symm ▸ stable g y hy)).elim
      · rwa [no _ hx, no _ hy] at e
    · intro x _
      by_cases hx : x ∈ B
      · rw [yes _ hx, L.colour_smul]
      · rw [no _ hx]
    · intro x xf y yf
      by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
      · rw [yes _ hx, yes _ hy]
        exact L.edge_smul g x y
      · exact cross _ hx _ hy yf
      · exact ⟨fun h => L.symm ((cross _ hy _ hx xf).mp (L.symm h)),
          fun h => L.symm ((cross _ hy _ hx xf).mpr (L.symm h))⟩
      · rw [no _ hx, no _ hy]
  refine ⟨h, ?_, fun w hw => (hh _ (Or.inr hw)).trans (yes _ (tb hw))⟩
  intro w hw
  rw [hh w (Or.inl hw)]
  by_cases wb : w ∈ B
  · exact (yes _ wb).trans (hg _ ⟨hw, bc wb⟩)
  · exact no _ wb

/-- An isomorphism between the two indicated induced subgraphs. -/
structure Translation (edge : W → W → Prop) (C C' : Set W) (τ υ : W → W) : Prop where
  maps : Set.MapsTo τ C C'
  inverse_maps : Set.MapsTo υ C' C
  left_inv : Set.LeftInvOn υ τ C
  right_inv : Set.LeftInvOn τ υ C'
  graph : ∀ x ∈ C, ∀ y ∈ C, edge (τ x) (τ y) ↔ edge x y

lemma Translation.symm (t : Translation edge C C' τ υ) : Translation edge C' C υ τ := by
  refine ⟨t.inverse_maps, t.maps, t.right_inv, t.left_inv, ?_⟩
  intro x hx y hy
  have e := t.graph _ (t.inverse_maps hx) _ (t.inverse_maps hy)
  rw [t.right_inv hx, t.right_inv hy] at e
  exact e.symm

include L in
/-- The hypothesis on colours relates each interior point to all points
    of the outer ball. Boundary colours need not be matched. -/
lemma Translation.joint (t : Translation edge C C' τ υ)
    (bc : B ⊆ C) (source : ∀ g : G, ∀ x ∈ C, g • x ∈ C)
    (stable : ∀ g : G, ∀ x ∈ C', g • x ∈ C')
    (reflects : ∀ x ∈ B, ∀ y ∈ C, colour (τ y) = colour (τ x) → colour y = colour x) :
    Joint G B C τ := by
  intro F T ffin fc tfin tb g h e
  let f : W → W := fun x => υ (h • τ x)
  have dom (x) (hx : x ∈ C) : f x ∈ C :=
    t.inverse_maps (stable h _ (t.maps hx))
  have comm (x) (hx : x ∈ C) : τ (f x) = h • τ x :=
    t.right_inv (stable h _ (t.maps hx))
  have fg (x) (hx : x ∈ F) : f x = g • x := by
    have sg : g • x ∈ C := by
      exact source g _ (fc hx)
    exact (congrArg υ (e x hx)).trans (t.left_inv sg)
  have ac : F ∪ T ⊆ C := Set.union_subset fc (Set.Subset.trans tb bc)
  obtain ⟨g', ge⟩ : ∃ g' : G, ∀ w ∈ F ∪ T, g' • w = f w := by
    apply L.extend f _ (ffin.union tfin)
    · intro x hx y hy eq
      apply t.left_inv.injOn (ac hx) (ac hy)
      apply smul_left_cancel h
      rw [← comm _ (ac hx), ← comm _ (ac hy), eq]
    · rintro x (xf|xt)
      · rw [fg x xf, L.colour_smul]
      · apply reflects x (tb xt) _ (dom _ (bc (tb xt)))
        rw [comm _ (bc (tb xt)), L.colour_smul]
    · intro x hx y hy
      rw [← t.graph _ (dom _ (ac hx)) _ (dom _ (ac hy)), comm _ (ac hx),
        comm _ (ac hy), L.edge_smul, t.graph _ (ac hx) _ (ac hy)]
  refine ⟨g', fun x hx => (ge _ (Or.inl hx)).trans (fg x hx), ?_⟩
  intro x hx
  rw [ge _ (Or.inr hx), comm x (bc (tb hx))]

include L in
/-- To extend the forward conjugate it suffices that the map preserves
    colours of pairs with equal source colour, including boundary pairs. -/
lemma forward_of_graph (inj : Set.InjOn τ C)
    (graph : ∀ x ∈ C, ∀ y ∈ C, edge (τ x) (τ y) ↔ edge x y)
    (stable : ∀ g : G, ∀ x ∈ C, g • x ∈ C)
    (pres : ∀ x ∈ C, ∀ y ∈ C, colour y = colour x → colour (τ y) = colour (τ x)) :
    Forward G C τ := by
  classical
  intro F ffin fc g
  -- This argument uses the inverse only on the set where τ is injective.
  let v : W → W := fun y => if e : ∃ x ∈ F, τ x = y then Classical.choose e else y
  have undo (x) (hx : x ∈ F) : v (τ x) = x := by
    have e : ∃ z ∈ F, τ z = τ x := ⟨x, hx, rfl⟩
    simp only [v, dif_pos e]
    exact inj (fc (Classical.choose_spec e).1) (fc hx) (Classical.choose_spec e).2
  let f : W → W := fun y => τ (g • v y)
  have comm (x) (hx : x ∈ F) : f (τ x) = τ (g • x) := by simp only [f, undo x hx]
  have gc (x) (hx : x ∈ F) := stable g _ (fc hx)
  obtain ⟨h, hh⟩ : ∃ h : G, ∀ y ∈ τ '' F, h • y = f y := by
    apply L.extend f _ (ffin.image τ)
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
      rw [comm _ hx, comm _ hy] at eq
      exact congrArg τ (smul_left_cancel g (inj (gc _ hx) (gc _ hy) eq))
    · rintro _ ⟨x,hx,rfl⟩
      rw [comm _ hx]
      exact pres _ (fc hx) _ (gc _ hx) (L.colour_smul g x)
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [comm _ hx, comm _ hy, graph _ (gc _ hx) _ (gc _ hy),
        graph _ (fc hx) _ (fc hy), L.edge_smul]
  exact ⟨h, fun x hx => (hh _ (Set.mem_image_of_mem τ hx)).trans (comm x hx)⟩

end Graph
end Direct.Locality
