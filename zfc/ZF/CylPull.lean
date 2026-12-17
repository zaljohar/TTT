import ZF.CylRead

/-! Pulling a representative back along the shift of streams preserves
locality. Only local events require shift-invariance. -/
namespace ZF.Cyl
open Stage Ultra Product TreeRec
variable {M : Type} (s : Str M)
def Pulled (I S f g : M) :=
  ∀ i j x, s.mem i I → Graph s S i j → (Graph s g i x ↔ Graph s f j x)

variable {s} {N I G U S D T X F f g f' g' : M}

theorem pull (h : Models s) (om : OrderMap s I G S)
    (sp : LocalSpace s I G X F) (hf : s.mem f F) :
    ∃ g, s.mem g F ∧ Pulled s I S f g := by
  obtain ⟨mf,J,hj,cj⟩ := (sp _).mp hf
  obtain ⟨K,hk,ck⟩ := om.2 J hj
  obtain ⟨A,ha⟩ := pairBox h I X
  obtain ⟨g,hg⟩ : ∃ g, ∀ z, s.mem z g ↔ s.mem z A ∧
    ∃ i j x, z = s.pair i x ∧ Graph s S i j ∧ Graph s f j x := by separate_fo h
  have pg : Pulled s I S f g := by
    intro i j x hi ij
    refine (hg _).trans ⟨?_,fun fx => ⟨ha _ _ hi (mf.entry h fx).2,i,j,x,rfl,ij,fx⟩⟩
    rintro ⟨_,a,b,y,e,ab,by'⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain rfl := om.1.1.2 i _ _ hi ij ab
    exact by'
  refine ⟨g,(sp _).mpr ⟨⟨⟨?_,?_⟩,?_⟩,K,hk,?_⟩,pg⟩
  · intro i hi
    obtain ⟨j,ij⟩ := om.1.1.1 _ hi
    obtain ⟨x,fx⟩ := mf.1.1 _ (om.1.entry h ij).2
    exact ⟨x,(pg _ _ _ hi ij).mpr fx⟩
  · intro i x y hi ix iy
    obtain ⟨j,ij⟩ := om.1.1.1 _ hi
    exact mf.1.2 _ _ _ (om.1.entry h ij).2 ((pg _ _ _ hi ij).mp ix) ((pg _ _ _ hi ij).mp iy)
  · intro z hz
    obtain ⟨_,i,j,x,e,ij,jx⟩ := (hg _).mp hz
    exact ⟨i,x,(om.1.entry h ij).1,(mf.entry h jx).2,e⟩
  · intro i j x hi hj' ij
    obtain ⟨a,ia⟩ := om.1.1.1 _ hi
    obtain ⟨b,jb⟩ := om.1.1.1 _ hj'
    rw [pg i a x hi ia,pg j b x hj' jb]
    exact cj _ _ _ (om.1.entry h ia).2 (om.1.entry h jb).2 (ck _ _ _ _ hi hj' ij ia jb)

theorem undo (h : Models s) (sys : System s N I G U S D T)
    (sp : LocalSpace s I G X F) (hg : s.mem g F) :
    ∃ f, s.mem f F ∧ Pulled s I S f g := by
  obtain ⟨f,hf,pf⟩ := pull h sys.2.2.2.1 sp hg
  exact ⟨f,hf,fun i j x hi ij => (pf j i x (sys.2.2.1.1.entry h ij).2
    (sys.2.2.2.2.1 i j hi ij)).symm⟩

theorem transport (h : Models s) (sys : System s N I G U S D T) {P R : M → Prop}
    (defP : ∃ A, ∀ i, s.mem i A ↔ s.mem i I ∧ P i)
    (loc : ∃ J, s.mem J G ∧ ∀ i j, s.mem i I → s.mem j I → Graph s J i j → (P i ↔ P j))
    (same : ∀ i j, s.mem i I → Graph s S i j → (R i ↔ P j)) :
    Large s U P ↔ Large s U R := by
  obtain ⟨A,ha⟩ := defP
  obtain ⟨J,hj,cj⟩ := loc
  have la : LocalSet s I G A := by
    refine ⟨J,hj,?_⟩
    intro i j hi hj' ij
    rw [ha,ha, and_iff_right hi,and_iff_right hj']
    exact cj i j hi hj' ij
  have pf := sys.2.1.1
  refine (large_congr pf (P := P) (D := fun i => s.mem i A)
    (fun i hi => ⟨fun a => (ha i).mpr ⟨hi,a⟩,fun e => ((ha i).mp e).2⟩)).trans
    ((sys.2.2.2.2.2.1 A la).trans (large_congr pf ?_))
  intro i hi
  constructor
  · rintro ⟨j,ij,ja⟩
    exact (same i j hi ij).mpr ((ha j).mp ja).2
  · intro e
    obtain ⟨j,ij⟩ := sys.2.2.1.1.1.1 i hi
    exact ⟨j,ij,(ha j).mpr ⟨(sys.2.2.1.1.entry h ij).2,(same i j hi ij).mp e⟩⟩

theorem pull_equal (h : Models s) (sys : System s N I G U S D T)
    (sp : LocalSpace s I G X F) (hf : s.mem f F) (hg : s.mem g F)
    (fp : Pulled s I S f f') (gp : Pulled s I S g g') :
    EqualMod s U f g ↔ EqualMod s U f' g' := by
  apply transport h sys (P := SameAt s f g) (R := SameAt s f' g')
  · separate_fo h
  · obtain ⟨_,J,hj,cj⟩ := (sp _).mp hf
    obtain ⟨_,K,hk,ck⟩ := (sp _).mp hg
    obtain ⟨L,hl,sj,sk⟩ := sys.1.2 _ _ hj hk
    exact ⟨L,hl,fun i j hi hj' ij => exists_congr fun x =>
      and_congr (cj i j x hi hj' (sj _ ij)) (ck i j x hi hj' (sk _ ij))⟩
  · exact fun i j hi ij => exists_congr fun x => and_congr (fp i j x hi ij) (gp i j x hi ij)

end ZF.Cyl
