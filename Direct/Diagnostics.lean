import Direct.Shifts

/-! Independent checks of the two limitations in the manuscript.
They are not prerequisites for the main existence theorem. -/
noncomputable section
namespace Direct.Diagnostics
open scoped Pointwise
open MulAction

variable (R : Rays) (p : ℕ → ℕ)

private theorem fresh_base (F : Set R.W) (hF : F.Finite) :
    ∃ x : R.region p, x.val ∉ F := by
  obtain ⟨z⟩ := R.nonempty_vertices
  obtain ⟨x,hx,hc,_⟩ := R.laws.fresh F hF (R.colour (R.move p z)) (fun _ => False)
  refine ⟨⟨x,?_⟩, hx⟩
  change p _ ≤ _
  rw [hc,R.move_ray,R.move_lev]
  omega

/-- The relation induced by a family of pairs in the second supported power. -/
def Partners (A : SPow R.G R.W (SPow R.G R.W (R.region p))) (x y : R.region p) :=
  x ≠ y ∧ ∃ s ∈ A.val, x ∈ s.val ∧ y ∈ s.val

private lemma Partners.symm {A : SPow R.G R.W (SPow R.G R.W (R.region p))}
    {x y : R.region p} (h : Partners R p A x y) : Partners R p A y x := by
  obtain ⟨hxy, s, hs, hx, hy⟩ := h
  exact ⟨hxy.symm, s, hs, hy, hx⟩

private lemma Partners.move {A : SPow R.G R.W (SPow R.G R.W (R.region p))}
    {x y : R.region p} (h : Partners R p A x y) (g : R.G) (hg : g • A = A) :
    Partners R p A (g • x) (g • y) := by
  obtain ⟨hxy, s, hs, hx, hy⟩ := h
  refine ⟨fun e => hxy (smul_left_cancel g e), g • s, ?_,
    Set.smul_mem_smul_set hx, Set.smul_mem_smul_set hy⟩
  rw [← hg]
  exact Set.smul_mem_smul_set hs

/-- Page 12. No represented family of unordered pairs partitions the base.
If x is outside a support of the family, the mate y must belong to the
support. Symmetry then forces x to belong to the support as well. -/
theorem no_perfect_matching (A : SPow R.G R.W (SPow R.G R.W (R.region p))) :
    ¬ (∀ x, ∃! y, Partners R p A x y) := by
  intro h
  obtain ⟨F,fin,hs⟩ := spow_support A
  have closed : ∀ x y, Partners R p A x y → y.val ∈ F := by
    intro x y hy
    have supp : Supports R.G (insert x.val F) y.val := by
      intro g hg
      have hgA := hs g (fun w hw => hg w (Or.inr hw))
      have hgx : g • x = x := Subtype.ext (hg _ (Or.inl rfl))
      have h' := hy.move R p g hgA
      rw [hgx] at h'
      have eq : g • y = y := (h x).unique h' hy
      exact congrArg Subtype.val eq
    rcases Locality.vertex_mem R.laws (fin.insert x.val) supp with e | e
    · exact (hy.1 (Subtype.ext e.symm)).elim
    · exact e
  obtain ⟨x,hx⟩ := fresh_base R p F fin
  obtain ⟨y,hy,_⟩ := h x
  exact hx (closed y x (hy.symm R p))

/-- Rotations of a three-point set. This is a subgroup of the full graph group. -/
private def rotations (a b c : R.W) : Subgroup R.G where
  carrier := {g | (g • a = a ∧ g • b = b ∧ g • c = c) ∨
    (g • a = b ∧ g • b = c ∧ g • c = a) ∨ (g • a = c ∧ g • b = a ∧ g • c = b)}
  one_mem' := Or.inl ⟨one_smul _ _,one_smul _ _,one_smul _ _⟩
  mul_mem' := by
    rintro g h (⟨ga,gb,gc⟩|⟨ga,gb,gc⟩|⟨ga,gb,gc⟩) (⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩) <;>
      simp only [Set.mem_setOf_eq,mul_smul,ha,hb,hc,ga,gb,gc] <;> simp
  inv_mem' := by
    rintro g (⟨ga,gb,gc⟩|⟨ga,gb,gc⟩|⟨ga,gb,gc⟩) <;>
      simp only [Set.mem_setOf_eq,inv_smul_eq_iff,ga,gb,gc] <;> simp


private theorem swap_two {a b c x : R.W} (ha : R.colour a = R.colour b)
    (hca : c ≠ a) (hcb : c ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hc : R.edge c a ↔ R.edge c b) (hx : R.edge x a ↔ R.edge x b) :
    ∃ g : R.G, g • a = b ∧ g • b = a ∧ g • c = c ∧ g • x = x := by
  classical
  let f := Equiv.swap a b
  let S : Set R.W := {c,x}
  have fS : ∀ w ∈ S, f w = w := by
    rintro w (rfl | rfl)
    · exact Equiv.swap_apply_of_ne_of_ne hca hcb
    · exact Equiv.swap_apply_of_ne_of_ne hxa hxb
  have same : ∀ w ∈ S, R.edge w a ↔ R.edge w b := by
    rintro w (rfl | rfl)
    · exact hc
    · exact hx
  have symm : ∀ u v, R.edge u v ↔ R.edge v u :=
    fun _ _ => ⟨fun h => R.laws.symm h, fun h => R.laws.symm h⟩
  have fa : f a = b := Equiv.swap_apply_left a b
  have fb : f b = a := Equiv.swap_apply_right a b
  obtain ⟨g,hg⟩ := R.laws.extend f (insert a (insert b S))
      ((((Set.finite_singleton x).insert c).insert b).insert a) f.injective.injOn (by
        rintro y (rfl | rfl | hy)
        · rw [fa, ha]
        · rw [fb, ha]
        · rw [fS _ hy]) (by
        rintro y (rfl | rfl | hy) z (rfl | rfl | hz)
        · exact iff_of_false (R.laws.irrefl _) (R.laws.irrefl _)
        · rw [fa,fb]; exact symm _ _
        · rw [fa, fS _ hz, symm b z, symm y z]; exact (same z hz).symm
        · rw [fb,fa]; exact symm _ _
        · exact iff_of_false (R.laws.irrefl _) (R.laws.irrefl _)
        · rw [fb, fS _ hz, symm a z, symm y z]; exact same z hz
        · rw [fS _ hy, fa]; exact (same y hy).symm
        · rw [fS _ hy, fb]; exact same y hy
        · rw [fS _ hy, fS _ hz])
  exact ⟨g, (hg a (Or.inl rfl)).trans fa, (hg b (Or.inr (Or.inl rfl))).trans fb,
    (hg c (Or.inr (Or.inr (Or.inl rfl)))).trans (fS c (Or.inl rfl)),
    (hg x (Or.inr (Or.inr (Or.inr rfl)))).trans (fS x (Or.inr rfl))⟩


private theorem invisible_swap {a b c : R.W} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (cab : R.colour a = R.colour b) (cbc : R.colour b = R.colour c)
    (eab : ¬ R.edge a b) (ebc : ¬ R.edge b c) (eca : ¬ R.edge c a) :
    ∃ t : R.G, t ∉ rotations R a b c ∧
      ∀ x : R.W, ∃ g ∈ rotations R a b c, g • x = t • x := by
  have eab' : ¬ R.edge b a := fun h => eab (R.laws.symm h)
  have ebc' : ¬ R.edge c b := fun h => ebc (R.laws.symm h)
  have eca' : ¬ R.edge a c := fun h => eca (R.laws.symm h)
  have u := fun {x : R.W} (ha : x ≠ a) (hb : x ≠ b) =>
    swap_two R cab hca hbc.symm ha hb (iff_of_false eca ebc')
  have v := fun {x : R.W} (hb : x ≠ b) (hc : x ≠ c) =>
    swap_two R cbc hab hca.symm hb hc (iff_of_false eab eca')
  have w := fun {x : R.W} (hc : x ≠ c) (ha : x ≠ a) =>
    swap_two R (cab.trans cbc).symm hbc hab.symm hc ha (iff_of_false ebc eab')
  obtain ⟨t,ta,tb,tc,_⟩ := u hca hbc.symm (iff_of_false eca ebc')
  refine ⟨t, ?_, ?_⟩
  · rintro (⟨h,-⟩|⟨-,-,h⟩|⟨h,-⟩)
    · exact hab (h.symm.trans ta)
    · exact hca (tc.symm.trans h)
    · exact hbc (ta.symm.trans h)
  intro x
  have cases3 :
      (x ≠ a ∧ x ≠ b ∧ (R.edge x a ↔ R.edge x b)) ∨
      (x ≠ b ∧ x ≠ c ∧ (R.edge x b ↔ R.edge x c)) ∨
      (x ≠ c ∧ x ≠ a ∧ (R.edge x c ↔ R.edge x a)) := by
    by_cases xa : x = a
    · subst x; exact Or.inr (Or.inl ⟨hab,hca.symm,iff_of_false eab eca'⟩)
    by_cases xb : x = b
    · subst x; exact Or.inr (Or.inr ⟨hbc,hab.symm,iff_of_false ebc eab'⟩)
    by_cases xc : x = c
    · subst x; exact Or.inl ⟨hca,hbc.symm,iff_of_false eca ebc'⟩
    by_cases pab : R.edge x a ↔ R.edge x b
    · exact Or.inl ⟨xa,xb,pab⟩
    by_cases pbc : R.edge x b ↔ R.edge x c
    · exact Or.inr (Or.inl ⟨xb,xc,pbc⟩)
    refine Or.inr (Or.inr ⟨xc,xa,?_⟩)
    by_cases eb : R.edge x b
    · exact iff_of_false (fun ec => pbc (iff_of_true eb ec))
        (fun ea => pab (iff_of_true ea eb))
    · exact iff_of_true (Classical.byContradiction fun ec => pbc (iff_of_false eb ec))
        (Classical.byContradiction fun ea => pab (iff_of_false ea eb))
  rcases cases3 with ⟨xa,xb,e⟩|⟨xb,xc,e⟩|⟨xc,xa,e⟩
  · obtain ⟨r,ra,rb,rc,rx⟩ := u xa xb e
    refine ⟨t * r, Or.inl ?_, by rw [mul_smul,rx]⟩
    simp only [mul_smul,ra,rb,rc,ta,tb,tc,and_self]
  · obtain ⟨r,rb,rc,ra,rx⟩ := v xb xc e
    refine ⟨t * r, Or.inr (Or.inl ?_), by rw [mul_smul,rx]⟩
    simp only [mul_smul,ra,rb,rc,ta,tb,tc,and_self]
  · obtain ⟨r,rc,ra,rb,rx⟩ := w xc xa e
    refine ⟨t * r, Or.inr (Or.inr ?_), by rw [mul_smul,rx]⟩
    simp only [mul_smul,ra,rb,rc,ta,tb,tc,and_self]


/-- Page 9. A finite support inside the base does not suffice for a transitive
action to occur at rank one. The rotations and all permutations on three
same-colour independent vertices cannot be distinguished by a subset of the base. -/
theorem rank_one_exception :
    ∃ (F : Set R.W) (H : Subgroup R.G), F.Finite ∧ F ⊆ R.region p ∧
    (∀ g : R.G, (∀ w ∈ F, g • w = w) → g ∈ H) ∧
    ∀ s : SPow R.G R.W (R.region p), stabilizer R.G s ≠ H := by
  obtain ⟨a',_⟩ := fresh_base R p ∅ Set.finite_empty
  let a := a'.val
  have ha : a ∈ R.region p := a'.property
  obtain ⟨b,hb,hbcol,heb⟩ := R.laws.fresh {a} (Set.finite_singleton a)
    (R.colour a) (fun _ => False)
  obtain ⟨c,hc,hccol,hec⟩ := R.laws.fresh {a,b} ((Set.finite_singleton b).insert a)
    (R.colour a) (fun _ => False)
  have ab : a ≠ b := fun h => hb h.symm
  have bc : b ≠ c := fun h => hc (Or.inr h.symm)
  have ca : c ≠ a := fun h => hc (Or.inl h)
  have eab : ¬ R.edge a b := fun h => ((heb a rfl).mp (R.laws.symm h)).2
  have ebc : ¬ R.edge b c := fun h => ((hec b (Or.inr rfl)).mp (R.laws.symm h)).2
  have eca : ¬ R.edge c a := fun h => ((hec a (Or.inl rfl)).mp h).2
  obtain ⟨t,ht,hw⟩ := invisible_swap R ab bc ca hbcol.symm (hbcol.trans hccol.symm) eab ebc eca
  refine ⟨{a,b,c}, rotations R a b c, ((Set.finite_singleton c).insert b).insert a,
    ?_,?_,?_⟩
  · rintro x (rfl | rfl | rfl)
    · exact ha
    · change p _ ≤ _
      rw [hbcol]
      exact ha
    · change p _ ≤ _
      rw [hccol]
      exact ha
  · intro g hg
    exact Or.inl ⟨hg _ (Or.inl rfl), hg _ (Or.inr (Or.inl rfl)),hg _ (Or.inr (Or.inr rfl))⟩
  intro s e
  apply ht
  rw [← e,mem_stabilizer_iff]
  apply Subtype.ext
  ext y
  obtain ⟨x,rfl⟩ : ∃ x : R.region p, t • x = y := ⟨t⁻¹ • y, smul_inv_smul _ _⟩
  obtain ⟨g,hg,hx⟩ := hw x.val
  have he : t • x = g • x := Subtype.ext hx.symm
  have hs : g • s = s := mem_stabilizer_iff.mp (e.symm ▸ hg)
  rw [spow_mem_smul,he]
  exact (spow_mem_smul g s x).symm.trans (by rw [hs])

end Direct.Diagnostics

