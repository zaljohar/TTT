import Direct.Atlas
/-! Equivariant bijections lift through the full sequence of supported powers.
No group law beyond the supplied actions is used in this step. -/
noncomputable section
namespace Direct.Intertwines
variable {G W : Type} [Group G] [MulAction G W]
  {A B : Chain G W} {i j : ℕ} {f : Equiv.Perm W}

lemma rev (h : Intertwines A B i j f) : Intertwines B A j i f.symm := by
  intro g x
  apply f.injective
  rw [Equiv.apply_symm_apply, h g, Equiv.apply_symm_apply]

lemma represent (h : Intertwines A B i j f) (y : W) :
    ∃ z, ∀ x, B.rel j (f x) z ↔ A.rel i x y := by
  obtain ⟨F, fin, fix⟩ := A.supp (i+1) y
  have hh : ∀ g : G, (∀ w ∈ F, g • w = w) → ∀ x, A.rel i (f.symm (B.act j g x)) y ↔
      A.rel i (f.symm x) y := by
    intro g hg x
    rw [h.rev g]
    simpa only [fix g hg] using A.stable i g (f.symm x) y
  obtain ⟨z, hz⟩ := B.close j (fun x => A.rel i (f.symm x) y) F fin hh
  exact ⟨z, fun x => by simpa only [Equiv.symm_apply_apply] using hz (f x)⟩

theorem lift (h : Intertwines A B i j f) :
    ∃ e : Equiv.Perm W, Intertwines A B (i+1) (j+1) e ∧
      ∀ x y, B.rel j (f x) (e y) ↔ A.rel i x y := by
  choose u hu using h.represent
  choose v hv using h.rev.represent
  have vu : Function.LeftInverse v u := by
    intro y
    apply A.ext i
    intro x
    simpa only [Equiv.symm_apply_apply] using (hv (u y) (f x)).trans (hu y x)
  have uv : Function.RightInverse v u := by
    intro y
    apply B.ext j
    intro x
    simpa only [Equiv.apply_symm_apply] using (hu (v y) (f.symm x)).trans (hv y x)
  refine ⟨⟨u, v, vu, uv⟩, ?_, fun x y => hu y x⟩
  intro g y
  change u _ = B.act _ _ (u _)
  apply B.ext j
  intro x
  obtain ⟨w, rfl⟩ := (B.act j g).surjective x
  obtain ⟨z, rfl⟩ := f.surjective w
  rw [B.stable, ← h g, hu, A.stable, hu]

theorem lifts (h : Intertwines A B i j f) :
    ∃ e : ℕ → Equiv.Perm W, e 0 = f ∧
      ∀ q x y, B.rel (j+q) (e q x) (e (q+1) y) ↔ A.rel (i+q) x y := by
  let E := fun q : ℕ => {k : Equiv.Perm W // Intertwines A B (i+q) (j+q) k}
  let up := fun (q : ℕ) (e : E q) =>
    (⟨e.property.lift.choose, e.property.lift.choose_spec.1⟩ : E (q+1))
  let e : ∀ q, E q := Nat.rec (motive := E) ⟨f,h⟩ up
  refine ⟨fun q => (e q).val, ?_, ?_⟩
  · simp [e]
  · intro q x y
    simpa [e, up] using (e q).property.lift.choose_spec.2 x y
end Direct.Intertwines
