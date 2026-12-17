import ZF.LosInduction

/-! A distinction between two columns is a local witness problem:
the test need only fix the zero link and the two representatives. -/
namespace ZF.Code.Los
open Stage Product Support Ultra Cyl
variable {M : Type} (s : Str M)

def Apart (V f g z x : M) :=
  ∃ E y d, Graph s V z E ∧ Graph s f z y ∧ Graph s g z d ∧
    ¬ (Edge s E (o s) x y ↔ Edge s E (o s) x d)

namespace Frame
variable {s} {H b I G U X V F Q P B A a C L T f g z E x y d : M}
variable (r : Los.Frame s H b I G U X V F Q P B A a C L T)
include r

theorem apart_iff (hf : s.mem f F) (hg : s.mem g F) (hz : s.mem z I)
    (he : Graph s V z E) (fy : Graph s f z y) (gd : Graph s g z d) :
    Apart s V f g z x ↔ ¬ (Edge s E (o s) x y ↔ Edge s E (o s) x d) := by
  refine ⟨?_,fun e => ⟨E,y,d,he,fy,gd,e⟩⟩
  rintro ⟨E',y',d',he',fy',gd',e⟩
  obtain rfl := r.factors.1.2 _ _ _ hz he he'
  obtain rfl := (r.family _ hf).2 _ _ _ hz fy fy'
  obtain rfl := (r.family _ hg).2 _ _ _ hz gd gd'
  exact e

theorem pick_apart (hf : s.mem f F) (hg : s.mem g F) :
    ∃ k, s.mem k F ∧ ∀ i x, s.mem i I → Graph s k i x →
      (∃ y, s.mem y X ∧ Apart s V f g i y) → Apart s V f g i x := by
  obtain ⟨mf,J,hJ,j⟩ := (r.space _).mp hf
  obtain ⟨mg,K,hK,k⟩ := (r.space _).mp hg
  obtain ⟨D,hD,dj,dk⟩ := r.base.2 J K hJ hK
  obtain ⟨Y,hY,pt⟩ := r.factors.2.2 _ _ (Shift.nz r.sy) (Shift.ns r.sy (Shift.nz r.sy))
  obtain ⟨W,hW,wd,wy⟩ := r.base.2 D Y hD hY
  have h : Models s := r.mod
  refine r.pickLocal (Apart s V f g) (by intro D; separate_fo h) hW ?_
  intro z z' x hz hz' e hx
  obtain ⟨E,he⟩ := r.factors.1.1 _ hz
  obtain ⟨E',he'⟩ := r.factors.1.1 _ hz'
  obtain ⟨y,fy⟩ := mf.1.1 _ hz
  obtain ⟨d,gd⟩ := mg.1.1 _ hz
  have fy' := (j _ _ _ hz hz' (dj _ (wd _ e))).mp fy
  have gd' := (k _ _ _ hz hz' (dk _ (wd _ e))).mp gd
  exact (r.apart_iff hf hg hz he fy gd).trans
    ((not_congr (iff_congr
      (pt _ _ _ _ _ _ hz hz' (wy _ e) he he' hx (MapInto.entry h mf fy).2)
      (pt _ _ _ _ _ _ hz hz' (wy _ e) he he' hx (MapInto.entry h mg gd).2))).trans
      (r.apart_iff hf hg hz' he' fy' gd').symm)

theorem ext {Y D : M} (hy : s.mem Y Q) (hd : s.mem D Q)
    (cols : ∀ x, s.mem x Q → (Edge s B (o s) x Y ↔ Edge s B (o s) x D)) :
    Y = D := by
  obtain ⟨f,hf,fy⟩ := r.pickRep hy
  obtain ⟨g,hg,gd⟩ := r.pickRep hd
  apply (match_eq r.mod r.ultra.1 r.family r.atom.1 r.atom.2.1 fy gd).mpr
  by_contra n
  have h : Models s := r.mod
  have diff : Large s U (fun z => ¬ SameAt s f g z) := by
    apply large_not r.ultra _ n
    separate_fo h
  obtain ⟨k,hk,pick⟩ := r.pick_apart hf hg
  obtain ⟨Z,hZ,kz⟩ := r.project hk
  have nz := Shift.nz r.sy
  have no := Shift.ns r.sy nz
  have same : Large s U (fun z => Rel s V (o s) (one s) k f z ↔ Rel s V (o s) (one s) k g z) := by
    refine large_iff_of_iff r.ultra ?_ ?_
      ((r.read _ _ _ _ _ _ nz no kz fy).symm.trans
        ((cols _ hZ).trans (r.read _ _ _ _ _ _ nz no kz gd))) <;> separate_fo h
  have empty : Large s U (fun _ => False) := by
    apply Large.combine r.ultra.1 diff same
    intro z hz ne e
    obtain ⟨E,t,wt⟩ := r.world hz
    obtain ⟨y,fy'⟩ := (r.family _ hf).1 _ hz
    obtain ⟨d,gd'⟩ := (r.family _ hg).1 _ hz
    obtain ⟨x,kx⟩ := (r.family _ hk).1 _ hz
    have found : ∃ u, s.mem u X ∧ Apart s V f g z u := by
      by_contra none
      have eq := (r.theory hz wt).1 _ _ (MapInto.entry h (r.maps _ hf) fy').2
        (MapInto.entry h (r.maps _ hg) gd').2 (fun u hu =>
          Classical.byContradiction fun n => none ⟨u,hu,E,y,d,wt.1,fy',gd',n⟩)
      subst d
      exact ne ⟨y,fy',gd'⟩
    have ncol := (r.apart_iff hf hg hz wt.1 fy' gd').mp (pick z x hz kx found)
    exact ncol ((r.rel_iff hz wt.1 hk hf kx fy').symm.trans
      (e.trans (r.rel_iff hz wt.1 hk hg kx gd')))
  obtain ⟨W,hW,empty⟩ := empty
  obtain ⟨z,hz⟩ := r.ultra.1.2.2.1 _ hW
  exact empty z hz

end Frame
end ZF.Code.Los
