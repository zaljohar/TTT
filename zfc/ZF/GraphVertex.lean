import ZF.GraphFiniteLaws

/-! A point fixed by the pointwise stabilizer of a finite set belongs
to it. This is the base support lemma in Section 2.4. -/
namespace ZF.Ray
open Stage

variable {M : Type} (s : Str M)
def Fixes (g U : M) := ∀ x, s.mem x U → Graph s g x x
def Rigid (W G : M) := ∀ U x, Tower.Fin s W U → s.mem x W →
  (∀ g, s.mem g G → Fixes s g U → Graph s g x x) → s.mem x U
def MoveOne (U x y f : M) := ∀ z, s.mem z f ↔
  (∃ t, s.mem t U ∧ z = s.pair t t) ∨ z = s.pair x y

variable {s} {N B C F S W E G A U x y a f : M}

theorem clone (h : Models s) (b : Built s N B C F S W E)
    (hu : Tower.Fin s W U) (hx : s.mem x W) (hc : Col s x a) :
    ∃ y, s.mem y W ∧ ¬ s.mem y U ∧ y ≠ x ∧ Col s y a ∧
      ∀ z, s.mem z U → (Edge s E x z ↔ Edge s E y z) := by
  obtain ⟨V,hV⟩ := h.adjoin U x
  obtain ⟨D,hD⟩ : ∃ D, ∀ t, s.mem t D ↔ s.mem t U ∧ Edge s E x t := by separate_fo h
  obtain ⟨y,hy,hc',hn,hf⟩ := freshPoint h b V D a (Tower.finIns hu hx hV)
    (hc.in_palette h b.vertices hx)
  refine ⟨y,hy,fun h1 => hn ((hV _).mpr (.inl h1)),fun h1 => hn ((hV _).mpr (.inr h1)),hc',?_⟩
  intro z hz
  obtain ⟨_,_,_,_,d,hd,_⟩ := b.position (hu.1 _ hz)
  rw [hf z d ((hV z).mpr (.inl hz)) hd,hD]
  exact ⟨fun e => ⟨Extend.may_touch h b.edges hc hd e,hz,e⟩,fun e => e.2.2⟩

theorem moveOne (h : Models s) (U x y : M) : ∃ f, MoveOne s U x y f := by
  obtain ⟨D,hD⟩ : ∃ D, ∀ z, s.mem z D ↔ ∃ t, s.mem t U ∧ z = s.pair t t := by
    replace_fo h
    exact fun t _ => ⟨_,rfl,fun _ e => e⟩
  obtain ⟨f,hf⟩ := h.adjoin D (s.pair x y)
  exact ⟨f,fun t => (hf t).trans (or_congr (hD t) Iff.rfl)⟩

theorem MoveOne.cases (m : MoveOne s U x y f) (h : Models s) {u v : M}
    (e : Graph s f u v) : (u = v ∧ s.mem u U) ∨ (u = x ∧ v = y) := by
  rcases (m _).mp e with ⟨z,hz,eq⟩|eq
  · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact .inl ⟨rfl,hz⟩
  · exact .inr (h.pair_inj.mp eq)

theorem noLoop (h : Models s) (b : Built s N B C F S W E) (hx : s.mem x W) : ¬ Edge s E x x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := (b.vertices _).mp hx
  exact edge_same h b.edges

theorem movePartial (h : Models s) (b : Built s N B C F S W E)
    (hu : Tower.Fin s W U) (hx : s.mem x W) (hy : s.mem y W) (hx' : ¬s.mem x U)
    (hy' : ¬s.mem y U) (cx : Col s x a) (cy : Col s y a)
    (adj : ∀ z, s.mem z U → (Edge s E x z ↔ Edge s E y z))
    (mf : MoveOne s U x y f) : FinPartial s W E f := by
  have diff (u : M) (mu : s.mem u U) : x=u ↔ y=u :=
    ⟨fun ex => (hx' (ex.symm ▸ mu)).elim,fun ey => (hy' (ey.symm ▸ mu)).elim⟩
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rcases (mf t).mp ht with ⟨v,hv,rfl⟩|rfl
    · exact ⟨v,v,rfl,hu.1 _ hv,hu.1 _ hv,fun _ => Iff.rfl⟩
    · exact ⟨x,y,rfl,hx,hy,fun d => ⟨fun e => cx.unique h e ▸ cy,fun e => cy.unique h e ▸ cx⟩⟩
  · intro u v p q uv pq
    rcases mf.cases h uv with ⟨rfl,mu⟩|⟨rfl,rfl⟩ <;>
      rcases mf.cases h pq with ⟨rfl,mp⟩|⟨rfl,rfl⟩
    · exact ⟨Iff.rfl,Iff.rfl⟩
    · exact ⟨by rw [eq_comm,eq_comm (a:=u) (b:=q)]; exact diff _ mu,
        ⟨fun he => edge_symm h b.edges ((adj _ mu).mp (edge_symm h b.edges he)),
         fun he => edge_symm h b.edges ((adj _ mu).mpr (edge_symm h b.edges he))⟩⟩
    · exact ⟨diff _ mp,adj _ mp⟩
    · exact ⟨iff_of_true rfl rfl,iff_of_false (noLoop h b hx) (noLoop h b hy)⟩
  · obtain ⟨V,hV⟩ := h.adjoin U x
    obtain ⟨Y,hY⟩ := h.adjoin V y
    refine ⟨Y,Tower.finIns (Tower.finIns hu hx hV) hy hY,?_⟩
    intro p q ep
    rcases mf.cases h ep with ⟨rfl,hp⟩|⟨rfl,rfl⟩
    · have hm := (hY _).mpr (.inl ((hV _).mpr (.inl hp)))
      exact ⟨hm,hm⟩
    · exact ⟨(hY _).mpr (.inl ((hV _).mpr (.inr rfl))),(hY _).mpr (.inr rfl)⟩

theorem rigid (h : Models s) (b : Built s N B C F S W E)
    (ag : Automorphisms s W E G A) : Rigid s W G := by
  intro U x hu hx hs
  by_contra hn
  obtain ⟨_,_,_,_,a,cx,_⟩ := b.position hx
  obtain ⟨y,hy,hn',ne,cy,adj⟩ := clone h b hu hx cx
  obtain ⟨f,hf⟩ := moveOne h U x y
  obtain ⟨g,hg,sub⟩ := finiteExtension h b ag f (movePartial h b hu hx hy hn hn' cx cy adj hf)
  have fix : Fixes s g U := fun z hz => sub _ ((hf _).mpr (.inl ⟨z,hz,rfl⟩))
  have xy : Graph s g x y := sub _ ((hf _).mpr (.inr rfl))
  apply ne
  exact (((ag.1 g).mp hg).2.2.2 x y x x xy (hs g hg fix)).1.mp rfl

end ZF.Ray
