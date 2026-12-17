import ZF.UltraTower

namespace ZF.Ultra
open TreeRec
variable {M : Type} {s : Str M} {K c T b x y z u C : M}

theorem allExtreme (h : Models s) (hb : Bottom s K b)
    (hc : Selector s K c) (hl : Least s K b c T) :
    ∀ x, s.mem x T → Extreme s K c T x := by
  obtain ⟨D,hd⟩ : ∃ D, ∀ w, s.mem w D ↔ s.mem w T ∧ Extreme s K c T w := by
    separate_fo h
  have st : Sub s D T := fun _ ha => ((hd _).mp ha).1
  have ht : Tower s K b c D := by
    refine ⟨?_,?_,?_⟩
    · refine (hd b).mpr ⟨hl.2.1.1,fun y z hy hs _ => ?_⟩
      exact (hs.2 (hb.2 _ (hl.1 _ hy))).elim
    · intro x y hx hs
      obtain ⟨tx,ex⟩ := (hd x).mp hx
      refine (hd _).mpr ⟨hl.2.1.2.1 x y tx hs,fun z w hz hyz hzw => ?_⟩
      have hzx := (sides h hb hc hl tx ex hs _ hz).resolve_right hyz.2
      obtain ⟨_,hxy,uniq⟩ := hc.facts (hl.1 _ tx) hs
      by_cases hxz : Sub s x z
      · have e : x = z := h.ext fun a => ⟨hxz a,hzx a⟩
        subst z
        rw [uniq _ hzw]
        exact sub_refl s y
      · exact trans (ex z w hz ⟨hzx,hxz⟩ hzw) hxy.1
    · intro C u sub hi ch j
      refine (hd _).mpr ⟨hl.2.1.2.2 _ _ (trans sub st) hi ch j,?_⟩
      intro y z hy hlt hs
      have exists_x : ∃ x, s.mem x C ∧ ¬ Sub s x y := by
        by_contra hn
        apply hlt.2
        exact union_le j fun x hx => Classical.byContradiction fun e => hn ⟨x,hx,e⟩
      obtain ⟨x,hx,hxy⟩ := exists_x
      obtain ⟨tx,ex⟩ := (hd x).mp (sub x hx)
      obtain ⟨w,hw⟩ := hc.next (hl.1 _ tx)
      have hxw := (hc.facts (hl.1 _ tx) hw).2.1.1
      have hyx := (sides h hb hc hl tx ex hw y hy).resolve_right
        (fun hwy => hxy (trans hxw hwy))
      exact trans (ex y z hy ⟨hyx,hxy⟩ hs) (le_union j hx)
  exact fun x hx => ((hd x).mp (hl.2.2 _ ht _ hx)).2

theorem chainTower (h : Models s) (hb : Bottom s K b)
    (hc : Selector s K c) (hl : Least s K b c T) : Chain s T := by
  intro x y hx hy
  obtain ⟨z,hz⟩ := hc.next (hl.1 _ hx)
  rcases sides h hb hc hl hx (allExtreme h hb hc hl _ hx) hz _ hy with h'|h'
  · exact .inr h'
  · exact .inl (trans (hc.facts (hl.1 _ hx) hz).2.1.1 h')

/-- Any family of sets with a least element and closed under unions of
nonempty chains has an inclusion-maximal member in the model. -/
theorem maximalMember (h : Models s) (hK : ClosedUnderUnions s K) (hb : Bottom s K b) :
    ∃ a, Maximal s K a := by
  by_contra hn
  obtain ⟨f,hf⟩ := selector h hn
  obtain ⟨L,hl⟩ := least h hK hb hf
  obtain ⟨u,hu⟩ := h.union L
  have ht : s.mem u L := hl.2.1.2.2 L u (sub_refl s L) ⟨b,hl.2.1.1⟩ (chainTower h hb hf hl) hu
  obtain ⟨v,hv⟩ := hf.next (hl.1 _ ht)
  have hvL := hl.2.1.2.1 _ _ ht hv
  exact (hf.facts (hl.1 _ ht) hv).2.1.2 (le_union hu hvL)

end ZF.Ultra
