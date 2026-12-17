import ZF.CylChoice

/-! One collection of quotient links on the common quotient of local
representatives. An arbitrary representative may be used at either end. -/
namespace ZF.Cyl
open Stage Ultra Product Code TreeRec
variable {M : Type} {s : Str M} {H b I U X F Q p V k l a d f g : M}

theorem large_congr (pf : Proper s I U) {P D : M → Prop}
    (e : ∀ i, s.mem i I → (P i ↔ D i)) :
    Large s U P ↔ Large s U D := by
  constructor
  · rintro ⟨A,ha,pa⟩
    exact ⟨A,ha,fun i hi => (e _ (pf.2.1 _ ha _ hi)).mp (pa i hi)⟩
  · rintro ⟨A,ha,da⟩
    exact ⟨A,ha,fun i hi => (e _ (pf.2.1 _ ha _ hi)).mpr (da i hi)⟩

theorem equal_quot (h : Models s) (pf : Proper s I U) (atq : Atomic s I U F Q p)
    (pa : Graph s p f a) (pd : Graph s p g d) : a = d ↔ EqualMod s U f g :=
  (atq.2.2.2.2.1 _ _ _ _ pa pd).trans (eq_event h pf).symm

theorem rel_change (pf : Proper s I U) (hf : FunctionOn s I f) (hg : FunctionOn s I g)
    {f' g' : M} (ef : EqualMod s U f f') (eg : EqualMod s U g g')
    (e : Large s U (Rel s V k l f g)) : Large s U (Rel s V k l f' g') := by
  have same : Large s U (fun i => SameAt s f f' i ∧ SameAt s g g' i) :=
    Large.combine pf ef eg (fun _ _ a b => ⟨a,b⟩)
  apply Large.combine pf same e
  rintro i hi ⟨⟨x,fx,fx'⟩,⟨y,gy,gy'⟩⟩ ⟨A,u,v,va,fu,gv,ed⟩
  obtain rfl := hf.2 i _ _ hi fx fu
  obtain rfl := hg.2 i _ _ hi gy gv
  exact ⟨A,x,y,va,fx',gy',ed⟩

theorem quotient_links (h : Models s) (sy : Syntax s (store s b) H)
    (pf : Proper s I U) (fam : Family s I F) (atq : Atomic s I U F Q p) (V : M) :
    ∃ B, Read s b U V p B := by
  obtain ⟨C,hC⟩ := pairBox h H H
  obtain ⟨D,hD⟩ := pairBox h Q Q
  obtain ⟨A,hA⟩ := pairBox h C D
  obtain ⟨B,hB⟩ : ∃ B, ∀ z, s.mem z B ↔ s.mem z A ∧
    ∃ k l a d f g, z = c s (c s k l) (c s a d) ∧
      Graph s p f a ∧ Graph s p g d ∧ Large s U (Rel s V k l f g) := by separate_fo h
  refine ⟨B,?_⟩
  intro k l f g a d nk nl pa pd
  have pp := atq.2.1.atPair h
  refine (hB _).trans ⟨?_,?_⟩
  · rintro ⟨_,k',l',a',d',u,v,e,ua,vd,ed⟩
    obtain ⟨e₁,e₂⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e₁
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e₂
    exact rel_change pf (fam _ ((pp _ _).mp ua).2.1) (fam _ ((pp _ _).mp vd).2.1)
      ((equal_quot h pf atq ua pa).mp rfl) ((equal_quot h pf atq vd pd).mp rfl) ed
  · exact fun ed => ⟨hA _ _ (hC _ _ (sy.2.2.2.2.1 _ nk) (sy.2.2.2.2.1 _ nl))
        (hD _ _ ((pp _ _).mp pa).1 ((pp _ _).mp pd).1),k,l,a,d,f,g,rfl,pa,pd,ed⟩
end ZF.Cyl
