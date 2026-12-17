import ZF.StabDelete

/-! Least finite supports and invariance under their subgroup. -/
namespace ZF.Stab
open Stage Ray Tower
variable {M : Type} (s : Str M)

def Essential (G W H x : M) :=
  ∀ T, Tower.Fin s W T → Sup s G H T → s.mem x T

def Prune (G W H F D U : M) :=
  ∀ x, s.mem x U ↔ s.mem x F ∧ (s.mem x D → Essential s G W H x)

variable {s} {N L C R J W E G A H F T D U x : M}

lemma essential_stable (h : Models s) (ag : Automorphisms s W E G A) (sg : Subgroup s G H)
    {g y : M} (hg : s.mem g H) (hx : Essential s G W H x) (xy : Graph s g x y) :
    Essential s G W H y := by
  intro T ht st
  have gg := sg.1 _ hg
  obtain ⟨i,ig,inv'⟩ := inv h ag gg
  have ih := sg.2.1 _ _ hg ig inv'
  obtain ⟨P,hp,bd⟩ := finImage h ((ag.permutations h).1 _ ig) ht
  obtain ⟨D,hd⟩ : ∃ D, ∀ z, s.mem z D ↔ s.mem z P ∧
    ∃ t, s.mem t T ∧ Graph s i t z := by separate_fo h
  have su : Sup s G H D := by
    intro k hk fixed
    obtain ⟨r,rg,m⟩ := mul h ag ig hk
    have rh : s.mem r H := by
      apply agree h ag sg st ih rg
      intro t e
      obtain ⟨z,tz⟩ := ((ag.1 _).mp ig).2.1 t (ht.1 _ e)
      have zp := bd _ _ e (((ag.1 _).mp ig).entry h tz).2.1 ((ag.2 _ _ _).mpr ⟨ig,tz⟩)
      exact ⟨z,tz,m _ _ _ tz (fixed _ ((hd _).mpr ⟨zp,t,e,tz⟩))⟩
    apply sg.2.2 _ _ _ hg rh hk
    intro u v w uv vw
    obtain ⟨z,uz⟩ := ((ag.1 _).mp hk).2.1 _ (((ag.1 _).mp gg).entry h uv).1
    obtain rfl := (((ag.1 _).mp rg).2.2.2 _ _ _ _ vw (m _ _ _ ((inv' _ _).mp uv) uz)).1.mp rfl
    exact uz
  obtain ⟨_,t,et,tx⟩ := (hd _).mp (hx D (finSub h hp (fun _ e => ((hd _).mp e).1)) su)
  obtain rfl := (((ag.1 _).mp gg).2.2.2 _ _ _ _ xy ((inv' _ _).mpr tx)).1.mp rfl
  exact et

lemma least (h : Models s) (b : Built s N L C R J W E) (ag : Automorphisms s W E G A)
    (sg : Subgroup s G H) (hf : Tower.Fin s W F) (sf : Sup s G H F) :
    ∃ U, Tower.Fin s W U ∧ Tower.Sub s U F ∧ Sup s G H U ∧ Stable s H U ∧
      ∀ x, s.mem x U ↔ Essential s G W H x := by
  obtain ⟨P,hp⟩ := h.power W
  obtain ⟨I,hi⟩ : ∃ I, ∀ D, s.mem D I ↔ s.mem D P ∧
    ∃ U, Prune s G W H F D U ∧ Sup s G H U := by separate_fo h
  have m : s.mem F I := by
    apply hf.2 I
    · exact (hi _).mpr ⟨(hp _).mpr (fin0 h W).1,F,fun x =>
        ⟨fun e => ⟨e,fun z => (h.empty _ z).elim⟩,And.left⟩,sf⟩
    · intro D x T di xw ad
      obtain ⟨dp,U,pu,su⟩ := (hi _).mp di
      have tp : s.mem T P := by
        apply (hp _).mpr
        intro z e
        rcases (ad _).mp e with d|rfl
        · exact (hp _).mp dp z d
        · exact xw
      apply (hi _).mpr
      refine ⟨tp,?_⟩
      by_cases bad : s.mem x U ∧ ¬ Essential s G W H x
      · obtain ⟨V,hv⟩ : ∃ V, ∀ z, s.mem z V ↔ s.mem z U ∧ z ≠ x := by separate_fo h
        have om : ∃ D', Tower.Fin s W D' ∧ Sup s G H D' ∧ ¬s.mem x D' := by
          by_contra hn
          exact bad.2 (fun D' fd ss => Classical.byContradiction (fun e => hn ⟨D',fd,ss,e⟩))
        obtain ⟨D',fd,ss,ne⟩ := om
        have fu := finSub h hf (T := U) (fun _ e => ((pu _).mp e).1)
        refine ⟨V,?_,delete h b ag sg fu su fd ss bad.1 ne hv⟩
        intro z
        rw [hv,pu]
        constructor
        · rintro ⟨⟨zf,ze⟩,zx⟩
          exact ⟨zf,fun zt => ze (((ad _).mp zt).resolve_right zx)⟩
        · rintro ⟨zf,ze⟩
          refine ⟨⟨zf,fun zd => ze ((ad _).mpr (.inl zd))⟩,?_⟩
          intro eq
          subst z
          exact bad.2 (ze ((ad _).mpr (.inr rfl)))
      · refine ⟨U,?_,su⟩
        intro z
        constructor
        · intro e
          obtain ⟨zf,ze⟩ := (pu _).mp e
          refine ⟨zf,fun zt => ?_⟩
          rcases (ad _).mp zt with d|eq
          · exact ze d
          · subst z
            exact Classical.byContradiction (fun k => bad ⟨e,k⟩)
        · exact fun e => (pu _).mpr ⟨e.1,fun zd => e.2 ((ad _).mpr (.inl zd))⟩
  obtain ⟨_,U,pu,su⟩ := (hi _).mp m
  have sub : Tower.Sub s U F := fun _ e => ((pu _).mp e).1
  have spec (x) : s.mem x U ↔ Essential s G W H x :=
    ⟨fun e => ((pu _).mp e).2 (sub _ e),fun e => (pu _).mpr ⟨e F hf sf,fun _ => e⟩⟩
  exact ⟨U,finSub h hf sub,sub,su,fun g x y hg hx xy =>
    (spec _).mpr (essential_stable h ag sg hg ((spec _).mp hx) xy),spec⟩

end ZF.Stab
