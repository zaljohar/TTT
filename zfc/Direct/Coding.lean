import Direct.GraphLaws
import Mathlib.Data.Set.Card

/-!
The stabilizers realized in one supported power. The arguments use only
finite extension and the extension of partial colour-preserving isomorphisms.
-/
noncomputable section
namespace Direct
open scoped Pointwise
open MulAction
universe u

namespace Coding

variable {G W C X : Type u} [Group G] [MulAction G W] [MulAction G X]
  {colour : W → C} {edge : W → W → Prop} {allow : C → C → Prop}
  (L : GraphLaws G W C colour edge allow)

def FixSupport (F : Set W) (H : Subgroup G) : Prop :=
  ∀ g : G, (∀ w ∈ F, g • w = w) → g ∈ H

/-- A single orbit at the preceding rank permits every required simultaneous
incidence test. Coordinates are indexed by vertices of F themselves. -/
def TestOrbit (G W X : Type u) [Group G] [MulAction G W] [MulAction G X]
    (edge : W → W → Prop) (F : Set W) : Prop :=
  ∃ (x : X) (q : W → W),
    (∀ g : G, g • x = x → ∀ w ∈ F, g • q w = q w) ∧
    ∀ A : Set W, A.Finite → F ⊆ A →
      ∃ a : G, ∀ w ∈ F, ∀ y ∈ A, edge (a • q w) y ↔ y = w

include L in
/-- Exact stabilizer via orbit tests. No separate choice of tuple enumeration
is needed, and the same proof also applies to the empty least support. -/
theorem exact_of_tests {F : Set W} {H : Subgroup G}
    (fin : F.Finite) (hf : FixSupport F H)
    (inv : ∀ h ∈ H, ∀ w ∈ F, h • w ∈ F)
    (test : TestOrbit G W X edge F) :
    ∃ (x : X) (s : SPow G W X), s.val ⊆ orbit G x ∧ stabilizer G s = H := by
  obtain ⟨x, q, hq, hp⟩ := test
  let R : Set X := {y | ∃ b : G, b • x = y ∧ ∃ h ∈ H, ∀ w ∈ F, edge (b • q w) (h • w)}
  have left : ∀ g ∈ H, g • R ⊆ R := by
    intro g hg
    apply Set.smul_set_subset_iff.mpr
    rintro y ⟨b, rfl, h, hh, hb⟩
    refine ⟨g*b, mul_smul _ _ _, g*h, H.mul_mem hg hh, ?_⟩
    intro w hw
    rw [mul_smul, mul_smul, L.edge_smul]
    exact hb w hw
  have eqR : ∀ g ∈ H, g • R = R := by
    intro g hg
    refine Set.Subset.antisymm (left g hg) ?_
    have h := Set.smul_set_mono (a := g) (left _ (H.inv_mem hg))
    rwa [smul_inv_smul] at h
  let s : SPow G W X := ⟨R, F, fin, fun g h => eqR g (hf g h)⟩
  refine ⟨x, s, ?_, ?_⟩
  · rintro y ⟨b, rfl, _⟩
    exact mem_orbit _ _
  ext g
  rw [mem_stabilizer_iff]
  constructor
  · intro hg
    have hgR : g • R = R := congrArg Subtype.val hg
    obtain ⟨a, ha⟩ := hp (F ∪ g⁻¹ • F)
      (fin.union (fin.image (fun w => g⁻¹ • w))) Set.subset_union_left
    have haR : a • x ∈ R := by
      refine ⟨a, rfl, 1, H.one_mem, ?_⟩
      intro w hw
      rw [one_smul]
      exact (ha w hw w (Or.inl hw)).mpr rfl
    have hga : g • (a • x) ∈ R := hgR ▸ Set.smul_mem_smul_set haR
    obtain ⟨b, hb, h, hh, he⟩ := hga
    have hc : g⁻¹ * h ∈ H := by
      apply hf
      intro w hw
      have hba : b • q w = g • (a • q w) := by
        have bf : ((g*a)⁻¹ * b) • x = x := by
          rw [mul_smul, hb, ← mul_smul g a, inv_smul_smul]
        have bh := hq _ bf w hw
        rw [mul_smul, inv_smul_eq_iff, mul_smul] at bh
        exact bh
      have hw' := he w hw
      rw [hba] at hw'
      rw [mul_smul]
      apply (ha w hw _ (Or.inr (Set.smul_mem_smul_set (inv h hh w hw)))).mp
      rw [← L.edge_smul g, smul_inv_smul]
      exact hw'
    have t := H.inv_mem (H.mul_mem hc (H.inv_mem hh))
    simpa only [mul_inv_cancel_right, inv_inv] using t
  · exact fun hg => Subtype.ext (eqR g hg)


include L in
/-- Two vertices of the same diagram over a finite set can be matched
while fixing that set, by extension of the one-point map. -/
theorem move_one {A : Set W} (fa : A.Finite) {x y : W}
    (hx : x ∉ A) (hy : y ∉ A) (col : colour y = colour x)
    (edges : ∀ a ∈ A, edge y a ↔ edge x a) :
    ∃ g : G, (∀ a ∈ A, g • a = a) ∧ g • x = y := by
  classical
  let f : W → W := Function.update id x y
  have fx : f x = y := Function.update_self _ _ _
  have fa' : ∀ a ∈ A, f a = a := by
    intro a ha
    exact Function.update_of_ne (show a ≠ x from fun e => hx (e ▸ ha)) _ _
  obtain ⟨g, hg⟩ := L.extend f (insert x A) (fa.insert x) (by
    rintro a (rfl | ha) b (rfl | hb) eq
    · rfl
    · rw [fx, fa' b hb] at eq
      exact (hy (eq.symm ▸ hb)).elim
    · rw [fa' a ha, fx] at eq
      exact (hy (eq ▸ ha)).elim
    · rwa [fa' a ha, fa' b hb] at eq) (by
    rintro a (rfl | ha)
    · rwa [fx]
    · rw [fa' a ha]) (by
    rintro a (rfl | ha) b (rfl | hb)
    · exact iff_of_false (L.irrefl _) (L.irrefl _)
    · rw [fx, fa' b hb]
      exact edges b hb
    · rw [fx, fa' a ha]
      exact ⟨fun h => L.symm ((edges a ha).mp (L.symm h)),
        fun h => L.symm ((edges a ha).mpr (L.symm h))⟩
    · rw [fa' a ha, fa' b hb])
  exact ⟨g, fun a ha => (hg a (Or.inr ha)).trans (fa' a ha),
    (hg x (Or.inl rfl)).trans fx⟩

include L in
/-- If a second support omits a vertex, it can be dropped from the first.
Only one fresh vertex is needed for this support-intersection argument. -/
theorem delete_one {H : Subgroup G} {F T : Set W}
    (ff : F.Finite) (ft : T.Finite) (sf : FixSupport F H) (st : FixSupport T H)
    {x : W} (_hx : x ∈ F) (hxt : x ∉ T) :
    FixSupport (F \ {x}) H := by
  classical
  intro g hg
  by_cases eg : g • x = x
  · apply sf
    intro w hw
    by_cases he : w = x
    · exact he.symm ▸ eg
    exact hg w ⟨hw,he⟩
  have gout : g • x ∉ F := by
    intro h
    have t := hg _ ⟨h, eg⟩
    exact eg (smul_left_cancel g t)
  let p := fun y => if y = x then edge (g • x) y else edge x y
  obtain ⟨z, hz, cz, ez⟩ := L.fresh (F ∪ T) (ff.union ft) (colour x) p
  obtain ⟨a, ha, ax⟩ := move_one L ((ff.sdiff (t := {x})).union ft)
    (x := x) (y := z) (by
      rintro (h | h)
      · exact h.2 rfl
      exact hxt h)
    (by
      rintro (h | h)
      · exact hz (Or.inl h.1)
      exact hz (Or.inr h)) cz (by
      intro w hw
      have ne : w ≠ x := by
        rcases hw with h | h
        · exact h.2
        exact fun e => hxt (e ▸ h)
      have wt : w ∈ F ∪ T := hw.imp (fun h => h.1) id
      rw [ez w wt, show p w = edge x w from ite_eq_right ne]
      exact ⟨And.right, fun h => ⟨L.allowed _ _ h,h⟩⟩)
  obtain ⟨b, hb, bz⟩ := move_one L ff (x := z) (y := g • x)
    (fun h => hz (Or.inl h)) gout ((L.colour_smul g x).trans cz.symm) (by
      intro w hw
      have pw : p w ↔ edge (g • x) w := by
        dsimp [p]
        split
        · exact Iff.rfl
        · have he := L.edge_smul g x w
          rw [hg w ⟨hw,by assumption⟩] at he
          exact he.symm
      rw [ez w (Or.inl hw), pw]
      refine ⟨fun h => ⟨?_, h⟩, And.right⟩
      rw [← L.colour_smul g x]
      exact L.allowed _ _ h)
  have hba : b * a ∈ H := H.mul_mem (sf _ hb) (st _ (fun w h => ha _ (Or.inr h)))
  have t : (b * a)⁻¹ * g ∈ H := by
    apply sf
    intro w hw
    rw [mul_smul, inv_smul_eq_iff, mul_smul]
    by_cases eq : w = x
    · rw [eq, ax, bz]
    · rw [ha w (Or.inl ⟨hw,eq⟩), hb w hw, hg w ⟨hw,eq⟩]
  simpa only [mul_inv_cancel_left] using H.mul_mem hba t


include L in
theorem least_support (H : Subgroup G) {B : Set W}
    (ha : ∃ F : Set W, F.Finite ∧ F ⊆ B ∧ FixSupport F H) :
    ∃ F : Set W, F.Finite ∧ F ⊆ B ∧ FixSupport F H ∧
      ∀ h ∈ H, ∀ w ∈ F, h • w ∈ F := by
  obtain ⟨A,fa,hb,sa⟩ := ha
  let Q := {F : Set W | F ⊆ A ∧ FixSupport F H}
  have fq : Q.Finite := fa.powerset.subset (fun _ h => h.1)
  obtain ⟨F, ⟨hF, sf⟩, m⟩ := fq.exists_minimal ⟨A, Set.Subset.rfl,sa⟩
  have ff := fa.subset hF
  refine ⟨F,ff, hF.trans hb, sf, ?_⟩
  intro h hh w hw
  have st : FixSupport (h⁻¹ • F) H := by
    intro a ha
    have t : h * a * h⁻¹ ∈ H := by
      apply sf
      intro v hv
      rw [mul_smul, mul_smul, ha _ (Set.smul_mem_smul_set hv), smul_inv_smul]
    simpa only [inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one] using
      H.mul_mem (H.inv_mem hh) (H.mul_mem t hh)
  by_contra hn
  have hout : w ∉ h⁻¹ • F := by
    intro he
    have ht := Set.smul_mem_smul_set (a := h) he
    rw [smul_inv_smul] at ht
    exact hn ht
  have hd := delete_one L ff (ff.image (fun w => h⁻¹ • w)) sf st hw hout
  have he : F ⊆ F \ {w} :=
    m (show F \ {w} ∈ Q from ⟨fun _ h => hF h.1,hd⟩) (fun _ h => h.1)
  exact (he hw).2 rfl


/-- Each vertex of B has an allowed test colour all of whose instances lie in A. -/
def Next (colour : W → C) (allow : C → C → Prop) (B A : Set W) : Prop :=
  ∀ w ∈ B, ∃ c : C, allow c (colour w) ∧ ∀ y, colour y = c → y ∈ A

/-- The data needed from a code is that its stabilizer is exactly the setwise
stabilizer of its finite argument. -/
def HasCodes (G W X : Type u) [Group G] [MulAction G W] [MulAction G X]
    (A : Set W) : Prop :=
  ∀ S : Set W, S.Finite → S ⊆ A →
    ∃ x : X, ∀ g : G, g • x = x ↔ g • S = S

/-- A tuple whose coordinates are distinct and independent. -/
structure Probes (colour : W → C) (edge : W → W → Prop) (F : Set W)
    (c : W → C) (q : W → W) : Prop where
  inj : Set.InjOn q F
  col : ∀ w ∈ F, colour (q w) = c w
  independent : ∀ w ∈ F, ∀ v ∈ F, ¬ edge (q w) (q v)

include L in
theorem make_probes {D F : Set W} (fd : D.Finite) (ff : F.Finite)
    {c : W → C} (hc : ∀ w ∈ F, allow (c w) (colour w)) :
    F ⊆ D → ∃ q : W → W, Probes colour edge F c q ∧ (∀ w ∈ F, q w ∉ D) ∧
      ∀ w ∈ F, ∀ y ∈ D, edge (q w) y ↔ y = w := by
  classical
  induction F, ff using Set.Finite.induction_on with
  | empty =>
    intro _
    refine ⟨id, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp
  | @insert a F hne ff ih =>
    intro sub
    obtain ⟨q, hq, out, he⟩ := ih (fun w hw => hc w (Or.inr hw)) (fun _ h => sub (Or.inr h))
    obtain ⟨z,hz,cz,ez⟩ := L.fresh (D ∪ q '' F) (fd.union (ff.image q))
      (c a) (fun y => y = a)
    let p := Function.update q a z
    have pa : p a = z := Function.update_self _ _ _
    have pf : ∀ w ∈ F, p w = q w :=
      fun w hw => Function.update_of_ne (show w ≠ a from fun e => hne (e ▸ hw)) _ _
    have nz : ∀ w ∈ F, ¬edge z (q w) := by
      intro w hw h
      have e := ((ez _ (Or.inr (Set.mem_image_of_mem _ hw))).mp h).2
      exact out w hw (e.symm ▸ sub (Or.inl rfl))
    refine ⟨p, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro w (rfl | hw) v (rfl | hv) e
      · rfl
      · rw [pa, pf v hv] at e
        exact (hz (Or.inr ⟨v,hv,e.symm⟩)).elim
      · rw [pf w hw, pa] at e
        exact (hz (Or.inr ⟨w,hw,e⟩)).elim
      · rw [pf w hw, pf v hv] at e
        exact hq.inj hw hv e
    · rintro w (rfl | hw)
      · rwa [pa]
      · rw [pf w hw, hq.col w hw]
    · rintro w (rfl | hw) v (rfl | hv)
      · exact L.irrefl _
      · rw [pa, pf v hv]
        exact nz v hv
      · rw [pf w hw, pa]
        exact fun h => nz w hw (L.symm h)
      · rw [pf w hw, pf v hv]
        exact hq.independent w hw v hv
    · rintro w (rfl | hw)
      · rw [pa]
        exact fun h => hz (Or.inl h)
      · rw [pf w hw]
        exact out w hw
    · rintro w (rfl | hw) y hy
      · rw [pa, ez _ (Or.inl hy)]
        exact ⟨And.right, fun e => ⟨e.symm ▸ hc w (Or.inl rfl), e⟩⟩
      · rw [pf w hw]
        exact he w hw y hy


include L in
theorem move_probes [Nonempty W] {F : Set W} (ff : F.Finite) {c : W → C}
    {p q : W → W} (hp : Probes colour edge F c p) (hq : Probes colour edge F c q) :
    ∃ g : G, ∀ w ∈ F, g • p w = q w := by
  let f := fun w => q (Function.invFunOn p F w)
  have hf : ∀ w ∈ F, f (p w) = q w := by
    intro w hw
    exact congrArg q (hp.inj.leftInvOn_invFunOn hw)
  obtain ⟨g,hg⟩ := L.extend f (p '' F) (ff.image p) (by
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ e
    rw [hf v hv, hf w hw] at e
    exact congrArg p (hq.inj hv hw e)) (by
    rintro _ ⟨v,hv,rfl⟩
    rw [hf v hv, hp.col v hv, hq.col v hv]) (by
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    rw [hf v hv, hf w hw]
    exact iff_of_false (hq.independent v hv w hw) (hp.independent v hv w hw))
  exact ⟨g,fun w hw => (hg _ (Set.mem_image_of_mem _ hw)).trans (hf _ hw)⟩

def neighbours (edge : W → W → Prop) (A : Set W) (w : W) : Set W :=
  {v | v ∈ A ∧ edge v w}

include L in
theorem degree_move (A : Set W) (g : G) (ha : g • A = A) (x : W) :
    (neighbours edge A (g • x)).ncard = (neighbours edge A x).ncard := by
  have he : neighbours edge A (g • x) = (fun y => g • y) '' neighbours edge A x := by
    ext z
    obtain ⟨y, rfl⟩ := MulAction.surjective g z
    change _ ↔ g • y ∈ g • neighbours edge A x
    rw [Set.smul_mem_smul_set_iff]
    change (g • y ∈ A ∧ edge (g • y) (g • x)) ↔ (y ∈ A ∧ edge y x)
    rw [L.edge_smul]
    have e : g • y ∈ A ↔ y ∈ A := by
      conv => lhs; rw [← ha]
      exact Set.smul_mem_smul_set_iff
    rw [e]
  rw [he, Set.ncard_image_of_injective _ (MulAction.injective g)]


def degree (edge : W → W → Prop) (A : Set W) (w : W) := (neighbours edge A w).ncard

include L in
theorem grow {A D : Set W} (inner : Next colour allow A A)
    (fd : D.Finite) (hd : D ⊆ A) {x : W} (hx : x ∈ D) (k : ℕ) :
    ∃ E : Set W, E.Finite ∧ D ⊆ E ∧ E ⊆ A ∧
      degree edge E x = degree edge D x + k ∧
      (∀ y ∈ D, y ≠ x → degree edge E y = degree edge D y) ∧
      (∀ y ∈ E, y ∉ D → degree edge E y = 1) := by
  induction k with
  | zero =>
    exact ⟨D,fd,Set.Subset.rfl,hd,rfl,fun _ _ _ => rfl,fun _ h hn => (hn h).elim⟩
  | succ k ih =>
    obtain ⟨E, fe, de, ea, dx, dy, dz⟩ := ih
    obtain ⟨c, hc, hs⟩ := inner x (hd hx)
    obtain ⟨z, hz, cz, ez⟩ := L.fresh E fe c (fun y => y = x)
    have ez' : ∀ y ∈ E, edge z y ↔ y = x := by
      intro y hy
      rw [ez _ hy]
      exact ⟨And.right, fun h => ⟨h.symm ▸ hc, h⟩⟩
    have unchanged : ∀ y ∈ E, y ≠ x → degree edge (insert z E) y = degree edge E y := by
      intro y hy hn
      unfold degree
      congr 1
      ext w
      change (w ∈ insert z E ∧ edge w y) ↔ (w ∈ E ∧ edge w y)
      constructor
      · rintro ⟨rfl | he, hw⟩
        · exact (hn ((ez' _ hy).mp hw)).elim
        · exact ⟨he,hw⟩
      · exact fun h => ⟨Or.inr h.1, h.2⟩
    refine ⟨insert z E,fe.insert _,fun _ h => Or.inr (de h),?_,?_,?_,?_⟩
    · rintro y (rfl|hy)
      · exact hs _ cz
      · exact ea hy
    · have h : neighbours edge (insert z E) x = insert z (neighbours edge E x) := by
        ext y
        change (y ∈ insert z E ∧ edge y x) ↔ (y = z ∨ (y ∈ E ∧ edge y x))
        constructor
        · rintro ⟨rfl|he,h⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨he,h⟩
        · rintro (rfl|h)
          · exact ⟨Or.inl rfl, (ez' _ (de hx)).mpr rfl⟩
          · exact ⟨Or.inr h.1,h.2⟩
      unfold degree at dx ⊢
      rw [h, Set.ncard_insert_of_notMem (show z ∉ neighbours edge E x from fun h => hz h.1) (fe.subset (fun _ h => h.1)), dx, Nat.add_assoc]
    · intro y hy ne
      exact (unchanged y (de hy) ne).trans (dy y hy ne)
    · rintro y (rfl|he) hn
      · have h : neighbours edge (insert y E) y = {x} := by
          ext w
          change (w ∈ insert y E ∧ edge w y) ↔ w = x
          constructor
          · rintro ⟨rfl|hw,h⟩
            · exact (L.irrefl _ h).elim
            · exact (ez' _ hw).mp (L.symm h)
          · rintro rfl
            exact ⟨Or.inr (de hx), L.symm ((ez' _ (de hx)).mpr rfl)⟩
        rw [degree,h,Set.ncard_singleton]
      · exact (unchanged y he (fun e => hn (e.symm ▸ hx))).trans (dz y he hn)


include L in
/-- Decorate a finite set with sufficiently many leaves to distinguish all
of its elements by degrees. Each step gives the new vertex more neighbours
than the previous size of the whole configuration. -/
theorem rigid_marking {A S : Set W} (inner : Next colour allow A A)
    (fs : S.Finite) (sa : S ⊆ A) :
    ∃ E : Set W, E.Finite ∧ S ⊆ E ∧ E ⊆ A ∧
      (∀ g : G, g • E = E → ∀ y ∈ S, g • y = y) := by
  have aux : ∀ Q : Set W, Q.Finite → Q ⊆ S →
      ∃ D : Set W, D.Finite ∧ S ⊆ D ∧ D ⊆ A ∧
        ∀ y ∈ Q, 2 ≤ degree edge D y ∧
          ∀ z ∈ D, degree edge D z = degree edge D y → z = y := by
    intro Q fq
    induction Q, fq using Set.Finite.induction_on with
    | empty =>
      exact fun _ => ⟨S, fs, Set.Subset.rfl, sa, fun _ h => h.elim⟩
    | @insert x Q hn _ ih =>
      intro sub
      obtain ⟨D,fd,sd,da,hq⟩ := ih (fun _ h => sub (Or.inr h))
      obtain ⟨E,fe,de,ea,dx,dy,dz⟩ :=
        grow L inner fd da (sd (sub (Or.inl rfl))) (D.ncard + 2)
      have bound : ∀ w, degree edge D w ≤ D.ncard := by
        intro w
        exact Set.ncard_le_ncard (fun _ h => h.1) fd
      refine ⟨E,fe,sd.trans de,ea,?_⟩
      intro y hy
      rcases hy with rfl | hy
      · refine ⟨by omega, ?_⟩
        intro z hz eq
        by_contra hne
        by_cases hd : z ∈ D
        · have h := dy z hd hne
          have u := bound z
          omega
        · have h := dz z hz hd
          omega
      · have yy := dy y (sd (sub (Or.inr hy))) (fun e => hn (e ▸ hy))
        obtain ⟨lb, one⟩ := hq y hy
        refine ⟨by omega,?_⟩
        intro z hz eq
        by_cases hd : z ∈ D
        · by_cases hzx : z = x
          · rw [hzx] at eq
            have h := bound y
            omega
          · exact one z hd ((dy z hd hzx).symm.trans (eq.trans yy))
        · have h := dz z hz hd
          omega
  obtain ⟨E,fe,se,ea,h⟩ := aux S fs Set.Subset.rfl
  refine ⟨E,fe,se,ea,?_⟩
  intro g hg y hy
  exact (h y hy).2 _ (Set.smul_set_subset_iff.mp (le_of_eq hg) (se hy))
    (degree_move L E g hg y)


include L in
theorem exact_stabilizer [Nonempty W] {A B : Set W}
    (step : Next colour allow B A) (inner : Next colour allow A A)
    (codes : HasCodes G W X A)
    (H : Subgroup G)
    (ha : ∃ F : Set W, F.Finite ∧ F ⊆ B ∧ (∀ g : G, (∀ w ∈ F, g • w = w) → g ∈ H)) :
    ∃ (x : X) (s : SPow G W X), s.val ⊆ orbit G x ∧ stabilizer G s = H := by
  classical
  obtain ⟨F, ff, fb, sf, hf⟩ := least_support L H ha
  apply exact_of_tests L ff sf hf
  have hc : ∀ w, ∃ c : C, w ∈ F →
      allow c (colour w) ∧ ∀ y, colour y = c → y ∈ A := by
    intro w
    by_cases h : w ∈ F
    · obtain ⟨c,sc⟩ := step w (fb h)
      exact ⟨c,fun _ => sc⟩
    exact ⟨colour w, fun hw => (h hw).elim⟩
  choose c hc using hc
  have he := fun w hw => (hc w hw).1
  obtain ⟨q, hq, _, _⟩ := make_probes L ff ff he Set.Subset.rfl
  have sub : q '' F ⊆ A := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hc w hw).2 _ (hq.col _ hw)
  obtain ⟨E,fe,se,ea,fix⟩ := rigid_marking L inner (ff.image q) sub
  obtain ⟨x,hx⟩ := codes E fe ea
  refine ⟨x, q, ?_, ?_⟩
  · intro g hg w hw
    exact fix g ((hx g).mp hg) _ (Set.mem_image_of_mem _ hw)
  intro D fd sub
  obtain ⟨p, hp, _, es⟩ := make_probes L fd ff he sub
  obtain ⟨g,hg⟩ := move_probes L ff hq hp
  refine ⟨g,?_⟩
  intro w hw y hy
  rw [hg w hw, es w hw y hy]


/-- Injective coding of points at the previous radius. -/
def PointCodes (G W X : Type u) [Group G] [MulAction G W] [MulAction G X]
    (A : Set W) : Prop :=
  ∃ f : ↥A → X, Function.Injective f ∧
    ∀ (g : G) (x y : A), y.val = g • x.val → f y = g • f x

/-- Code a finite set by the union of its neighbourhoods in the previous ball.
The code is first defined on arbitrary subsets to make the action transparent. -/
def marks (edge : W → W → Prop) {A : Set W} (f : ↥A → X) (S : Set W) : Set X :=
  {x | ∃ w : A, f w = x ∧ ∃ v ∈ S, edge w.val v}

include L in
theorem code_step {A B : Set W}
    (step : Next colour allow B A)
    (stable : ∀ (g : G) w, w ∈ A → g • w ∈ A)
    (stableB : ∀ (g : G) w, w ∈ B → g • w ∈ B)
    (h : PointCodes G W X A) :
    PointCodes G W (SPow G W X) B ∧ HasCodes G W (SPow G W X) B := by
  obtain ⟨f, fi, fe⟩ := h
  let m := marks edge f
  have ms : ∀ (S : Set W) (g : G), m (g • S) = g • m S := by
    intro S g
    ext x
    constructor
    · rintro ⟨w,rfl,v,hv,hw⟩
      obtain ⟨u,hu,rfl⟩ := Set.mem_smul_set.mp hv
      let z : A := ⟨g⁻¹ • w.val, stable _ _ w.property⟩
      have ze : w.val = g • z.val := (smul_inv_smul g w.val).symm
      rw [fe g z w ze, Set.smul_mem_smul_set_iff]
      refine ⟨z,rfl,u,hu,?_⟩
      apply (L.edge_smul g _ _).mp
      rwa [← ze]
    · intro hx
      obtain ⟨_,⟨w,rfl,v,hv,hw⟩,rfl⟩ := Set.mem_smul_set.mp hx
      let z : A := ⟨g • w.val, stable _ _ w.property⟩
      exact ⟨z, fe g w z rfl, g • v, Set.smul_mem_smul_set hv,
        (L.edge_smul g _ _).mpr hw⟩
  have mt : ∀ {S T : Set W}, S ⊆ B → T.Finite → m S ⊆ m T → S ⊆ T := by
    intro S T sub ft hs v hv
    obtain ⟨c,hc,ca⟩ := step v (sub hv)
    obtain ⟨z,_,cz,ez⟩ := L.fresh (insert v T) (ft.insert v) c (fun y => y = v)
    let w : A := ⟨z,ca z cz⟩
    have hw : f w ∈ m S := ⟨w,rfl,v,hv,(ez v (Or.inl rfl)).mpr ⟨hc,rfl⟩⟩
    obtain ⟨u,eu,y,hy,ey⟩ := hs hw
    rw [fi eu] at ey
    exact ((ez y (Or.inr hy)).mp ey).2 ▸ hy
  have mi : ∀ {S T : Set W}, S.Finite → T.Finite → S ⊆ B → T ⊆ B → m S = m T → S = T :=
    fun hs ht sb tb eq => Set.Subset.antisymm (mt sb ht eq.le) (mt tb hs eq.ge)
  have supp (S : Set W) (fs : S.Finite) : HasSupport G W (m S) := by
    refine ⟨S,fs,fun g hg => ?_⟩
    have ee : g • S = S := by
      ext v
      constructor
      · intro hv
        obtain ⟨w,hw,rfl⟩ := Set.mem_smul_set.mp hv
        rwa [hg w hw]
      · exact fun hv => Set.mem_smul_set.mpr ⟨v,hv,hg v hv⟩
    rw [← ms,ee]
  constructor
  · let p : ↥B → SPow G W X :=
      fun v => ⟨m {v.val},supp _ (Set.finite_singleton _)⟩
    refine ⟨p,?_,?_⟩
    · intro x y hxy
      exact Subtype.ext (Set.singleton_injective
        (mi (Set.finite_singleton _) (Set.finite_singleton _)
          (Set.singleton_subset_iff.mpr x.property) (Set.singleton_subset_iff.mpr y.property)
          (congrArg Subtype.val hxy)))
    · intro g x y ey
      apply Subtype.ext
      change m {y.val} = g • (m {x.val})
      rw [← ms, Set.smul_set_singleton, ey]
  · intro S fs sb
    refine ⟨⟨m S, supp _ fs⟩, ?_⟩
    intro g
    constructor
    · intro eq
      apply mi (fs.image (fun w => g • w)) fs (Set.smul_set_subset_iff.mpr
        (fun w hw => stableB g w (sb hw))) sb
      exact (ms S g).trans (congrArg Subtype.val eq)
    · intro eq
      apply Subtype.ext
      exact (ms S g).symm.trans (congrArg m eq)

end Coding
end Direct

