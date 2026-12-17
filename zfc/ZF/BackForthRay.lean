import ZF.BackForthBase
import ZF.GraphSets

/-! The concrete graph has an internal time relation, obtained by
    Separation inside the set of pairs of indices and vertices. -/
namespace ZF.BackForth
open Stage
variable {M : Type} {s : Str M} {N C F W T X : M}

theorem timeGraph (h : Models s) (n : Ray.Omega s N) (verts : Ray.Vertices s N C F W) :
    ∃ T, ∀ i x, Graph s T i x ↔ Num s i ∧ Ray.AtTime s C F i x := by
  obtain ⟨B,hB⟩ := TreeRec.pairBox h N W
  obtain ⟨T,hT⟩ : ∃ T, ∀ z, s.mem z T ↔ s.mem z B ∧
      ∃ i x, z = s.pair i x ∧ s.mem i N ∧ Ray.AtTime s C F i x := by separate_fo h
  refine ⟨T,?_⟩
  intro i x
  refine (hT _).trans ⟨?_,?_⟩
  · rintro ⟨_,j,y,e,hj,hy⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact ⟨(n _).mp hj,hy⟩
  · rintro ⟨hi,hx⟩
    have hin := (n i).mpr hi
    exact ⟨hB i x hin ((verts _).mpr ⟨i,hin,hx⟩),i,x,rfl,hin,hx⟩

theorem rayTimes (n : Ray.Omega s N) (verts : Ray.Vertices s N C F W)
    (tr : ∀ i x, Graph s T i x ↔ Num s i ∧ Ray.AtTime s C F i x)
    (sub : ∀ x, s.mem x X → s.mem x W) : Times s T X := by
  intro x hx
  obtain ⟨i,hi,atx⟩ := (verts _).mp (sub x hx)
  have ni := (n i).mp hi
  exact ⟨i,ni,(tr _ _).mpr ⟨ni,atx⟩⟩

end ZF.BackForth
