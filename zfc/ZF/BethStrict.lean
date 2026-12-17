import ZF.BethGraph
import ZF.CountPair
import ZF.CardinalSelect

/-!
# The strict hereditary cardinal inequality in first-order ZFC

H L x means that some transitive set containing x is strictly smaller
than L under injection comparison. This definition uses no ordinal
notation, cardinal representatives or external interpretation of L.
-/
namespace ZF.Beth
open Stage
variable {M : Type} (s : Str M)
def H (L x : M) :=
  ∃ A, Tr s A ∧ s.mem x A ∧ Tower.Embeds s A L ∧ ¬ Tower.Embeds s L A
variable {s} {N B C D L X P x : M}

theorem cantor (h : Models s) (pow : ∀ u, s.mem u P ↔ TreeRec.Sub s u X) :
    ¬ Tower.Embeds s P X := by
  rintro ⟨f,total,inj⟩
  obtain ⟨Y,hy⟩ : ∃ Y, ∀ a, s.mem a Y ↔ s.mem a X ∧
      ∃ U, s.mem U P ∧ Graph s f U a ∧ ¬ s.mem a U := by separate_fo h
  have yp := (pow Y).mpr fun a ha => ((hy a).mp ha).1
  obtain ⟨a,ax,ya⟩ := total Y yp
  have bad : ¬ s.mem a Y := by
    intro ay
    obtain ⟨_,U,up,ua,neg⟩ := (hy a).mp ay
    have e := (inj Y U a a yp up ax ax ya ua).mpr rfl
    exact neg (e ▸ ay)
  exact bad ((hy _).mpr ⟨ax,Y,yp,ya,bad⟩)

theorem Closed.strict (cl : Closed s L) (h : Models s) (xl : s.mem X L) :
    Tower.Embeds s X L ∧ ¬ Tower.Embeds s L X := by
  refine ⟨Tower.Select.subset_embed h (fun _ e => cl.trans xl e),?_⟩
  intro big
  obtain ⟨Y,yl,pow⟩ := cl.power xl
  exact cantor h pow (Orbit.embeds_trans h
    (Tower.Select.subset_embed h (fun _ e => cl.trans yl e)) big)

theorem Four.strict (four : Four s N B C D L) (h : Models s)
    (sm : Hereditary s D x) : H s L x := by
  obtain ⟨F,n,Y,A,it,nn,ny,tr,xa,ay⟩ := sm
  have cl := (four.closures h).2.2.2
  have yl := cl.levels h (four.2.2.2.2.start h) it nn ny
  obtain ⟨le,lt⟩ := cl.strict h yl
  exact ⟨A,tr,xa,Orbit.embeds_trans h ay le,fun la => lt (Orbit.embeds_trans h la ay)⟩

end ZF.Beth
