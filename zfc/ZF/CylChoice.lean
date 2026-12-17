import ZF.Cylinder

/-! The selector sees the entire fibre at once. Hence its value depends
on no more coordinates than the relation from which it chooses. -/
namespace ZF.Cyl
open Stage Ultra Product TreeRec Code
variable {M : Type} {s : Str M} {I G X F J K R i j : M}

theorem local_space (h : Models s) (I G X : M) : ∃ F, LocalSpace s I G X F := by
  obtain ⟨Y,hy⟩ := Product.space h I X
  obtain ⟨F,hf⟩ : ∃ F, ∀ f, s.mem f F ↔ s.mem f Y ∧ Local s I G f := by separate_fo h
  exact ⟨F,fun f => (hf _).trans (and_congr (hy _) Iff.rfl)⟩

theorem witness_agrees (hi : s.mem i I) (hj : s.mem j I)
    (d : ∀ x, s.mem x X → (Graph s R i x ↔ Graph s R j x)) (x : M) :
    Witness s I X K R i x → Witness s I X K R j x := by
  rintro ⟨_,hx,A,ha,ak⟩
  refine ⟨hj,hx,A,fun y => (ha y).trans (and_congr_right fun hy => ?_),ak⟩
  have e : AnyAt s X R i ↔ AnyAt s X R j :=
    exists_congr fun z => and_congr_right fun hz => d z hz
  exact imp_congr e (d y hy)

theorem local_choice (h : Models s) (ne : Inh s X) (sp : LocalSpace s I G X F) :
    LocalChoice s I G X F := by
  rintro R ⟨J,hj,l⟩
  obtain ⟨K,hK⟩ := Product.pick h X
  obtain ⟨P,hp⟩ := pairBox h I X
  obtain ⟨f,hf⟩ : ∃ f, ∀ t, s.mem t f ↔ s.mem t P ∧
      ∃ i x, t = s.pair i x ∧ Witness s I X K R i x := by separate_fo h
  have atp (i x) : Graph s f i x ↔ Witness s I X K R i x := by
    rw [Graph,hf]
    constructor
    · rintro ⟨_,j,y,eq,hy⟩
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
      exact hy
    · exact fun e => ⟨hp _ _ e.1 e.2.1,i,x,rfl,e⟩
  refine ⟨f,(sp _).mpr ⟨⟨⟨?_,?_⟩,?_⟩,J,hj,?_⟩,?_⟩
  · intro i hi
    obtain ⟨x,_,_,e⟩ := witness_at h hK ne R hi
    exact ⟨x,(atp _ _).mpr ((e _).mpr rfl)⟩
  · intro i x y hi hx hy
    obtain ⟨z,_,_,e⟩ := witness_at h hK ne R hi
    exact ((e _).mp ((atp _ _).mp hx)).trans ((e _).mp ((atp _ _).mp hy)).symm
  · intro t ht
    obtain ⟨_,i,x,rfl,e⟩ := (hf t).mp ht
    exact ⟨i,x,e.1,e.2.1,rfl⟩
  · intro i j x hi hh ij
    have d := fun y hy => l i j y hi hh ij hy
    rw [atp,atp]
    exact ⟨witness_agrees hi hh d x,witness_agrees hh hi (fun y hy => (d y hy).symm) x⟩
  · intro i hi a
    obtain ⟨x,_,xr,e⟩ := witness_at h hK ne R hi
    exact ⟨x,(atp _ _).mpr ((e _).mpr rfl),xr a⟩

theorem local_inh (h : Models s) (base : Base s G) (lc : LocalChoice s I G X F) : Inh s F := by
  obtain ⟨J,hj⟩ := base.1
  obtain ⟨f,hf,_⟩ := lc s.zero ⟨J,hj,fun _ _ _ _ _ _ _ =>
    ⟨fun t => (h.empty _ t).elim,fun t => (h.empty _ t).elim⟩⟩
  exact ⟨f,hf⟩

end ZF.Cyl
