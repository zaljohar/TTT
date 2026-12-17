import ZF.StabBase

/-! Deletion of a redundant support vertex, and the invariant core of
a finite support. We remove precisely those vertices omitted by some
finite support. This avoids an appeal to external finiteness. -/
namespace ZF.Stab
open Stage Ray Tower

variable {M : Type} {s : Str M} {N L C R J W E G A H F T D x : M}

lemma move (h : Models s) (b : Built s N L C R J W E) (ag : Automorphisms s W E G A)
    {a y : M} (hd : Tower.Fin s W D) (hx : s.mem x W) (hy : s.mem y W)
    (nx : ¬s.mem x D) (ny : ¬s.mem y D) (cx : Col s x a) (cy : Col s y a)
    (ad : ∀ z, s.mem z D → (Edge s E x z ↔ Edge s E y z)) :
    ∃ g, s.mem g G ∧ Fixes s g D ∧ Graph s g x y := by
  obtain ⟨f,hf⟩ := moveOne h D x y
  obtain ⟨g,hg,sf⟩ := finiteExtension h b ag f (movePartial h b hd hx hy nx ny cx cy ad hf)
  exact ⟨g,hg,fun z hz => sf _ ((hf _).mpr (.inl ⟨z,hz,rfl⟩)),sf _ ((hf _).mpr (.inr rfl))⟩

lemma delete (h : Models s) (b : Built s N L C R J W E) (ag : Automorphisms s W E G A)
    (sg : Subgroup s G H) (hf : Tower.Fin s W F) (sf : Sup s G H F)
    (ht : Tower.Fin s W T) (st : Sup s G H T) (xf : s.mem x F) (xt : ¬s.mem x T)
    (hd : ∀ z, s.mem z D ↔ s.mem z F ∧ z ≠ x) : Sup s G H D := by
  intro g hg fg
  by_cases xx : Graph s g x x
  · apply sf _ hg
    intro z hz
    by_cases e : z = x
    · exact e.symm ▸ xx
    · exact fg _ ((hd _).mpr ⟨hz,e⟩)
  have aut := (ag.1 _).mp hg
  have xw := hf.1 _ xf
  obtain ⟨y,xy⟩ := aut.2.1 _ xw
  obtain ⟨_,yw,col⟩ := aut.entry h xy
  obtain ⟨_,_,_,_,a,ca,_⟩ := b.position xw
  have cy := (col _).mp ca
  have yf : ¬s.mem y F := by
    intro e
    have ne : y ≠ x := fun eq => xx (eq ▸ xy)
    exact ne ((aut.2.2.2 _ _ _ _ xy (fg _ ((hd _).mpr ⟨e,ne⟩))).1.mpr rfl).symm
  obtain ⟨U,hu⟩ := h.binUnion D T
  have xu : ¬s.mem x U := fun e =>
    (((hd _).mp (((hu _).mp e).resolve_right xt)).2 rfl)
  obtain ⟨P,hp,fp,tp⟩ := finUnion h hf ht
  have fu : Tower.Fin s W U := by
    apply finSub h hp
    intro z hz
    exact ((hu _).mp hz).elim (fun d => fp _ ((hd _).mp d).1) (tp _)
  obtain ⟨V,hv⟩ := h.adjoin U x
  have fv := finIns fu xw hv
  have sub : Tower.Sub s F V := by
    intro z hz
    by_cases e : z = x
    · exact (hv _).mpr (.inr e)
    · exact (hv _).mpr (.inl ((hu _).mpr (.inl ((hd _).mpr ⟨hz,e⟩))))
  obtain ⟨M',hm⟩ : ∃ M', ∀ z, s.mem z M' ↔ s.mem z V ∧
    ((z = x ∧ Edge s E y x) ∨ (z ≠ x ∧ Edge s E x z)) := by separate_fo h
  obtain ⟨z,zw,cz,zv,inc⟩ := freshPoint h b V M' a fv (ca.in_palette h b.vertices xw)
  have zu : ¬s.mem z U := fun e => zv ((hv _).mpr (.inl e))
  have sim (u) (e : s.mem u U) : Edge s E x u ↔ Edge s E z u := by
    have ne : u ≠ x := fun eq => xu (eq ▸ e)
    obtain ⟨_,_,_,_,d,cd,_⟩ := b.position (fu.1 _ e)
    have uv := (hv _).mpr (.inl e)
    rw [inc u d uv cd,hm]
    refine ⟨fun ed => ⟨Extend.may_touch h b.edges ca cd ed,uv,.inr ⟨ne,ed⟩⟩,?_⟩
    rintro ⟨_,_,(⟨eq,_⟩|⟨_,ed⟩)⟩
    · exact (ne eq).elim
    · exact ed
  have sim' (u) (e : s.mem u F) : Edge s E z u ↔ Edge s E y u := by
    by_cases eq : u = x
    · subst u
      rw [inc x a (sub _ xf) ca,hm]
      refine ⟨?_,fun ed => ⟨Extend.may_touch h b.edges cy ca ed,sub _ xf,.inl ⟨rfl,ed⟩⟩⟩
      rintro ⟨_,_,(⟨_,ed⟩|⟨ne,_⟩)⟩
      · exact ed
      · exact (ne rfl).elim
    · have d := (hd _).mpr ⟨e,eq⟩
      exact (sim u ((hu _).mpr (.inl d))).symm.trans (aut.2.2.2 _ _ _ _ xy (fg _ d)).2
  obtain ⟨p,pg,pu,px⟩ := move h b ag fu xw zw xu zu ca cz sim
  obtain ⟨q,qg,qf,qz⟩ := move h b ag hf zw yw (fun e => zv (sub _ e)) yf cz cy sim'
  obtain ⟨k,kg,m⟩ := mul h ag pg qg
  have ph := st _ pg (fun u e => pu _ ((hu _).mpr (.inr e)))
  apply agree h ag sg sf (sg.2.2 _ _ _ ph (sf _ qg qf) kg m) hg
  intro u e
  by_cases eq : u = x
  · subst u
    exact ⟨y,m _ _ _ px qz,xy⟩
  · have d := (hd _).mpr ⟨e,eq⟩
    exact ⟨u,m _ _ _ (pu _ ((hu _).mpr (.inl d))) (qf _ e),fg _ d⟩

end ZF.Stab
