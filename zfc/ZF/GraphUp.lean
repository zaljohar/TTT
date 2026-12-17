import ZF.GraphSize
import ZF.GraphHomogeneous

/-! The same first-order graph witnesses homogeneity, the upward
isomorphism and the two carrier embeddings for each colour. -/
namespace ZF.Ray
open Stage
variable {M : Type} {s : Str M} {N B C F S W E : M}

theorem upIso (h : Models s) (b : Built s N B C F S W E) : ∃ g, UpIso s W E g := by
  obtain ⟨R,hr⟩ := upRelation h C
  obtain ⟨g,hg⟩ := homogeneous h b (hr.compatible h) (empty_iso h)
  exact ⟨g,hr.iso h b hg⟩

def UpGraph (s : Str M) :=
  ∃ N B C F S W E g, Built s N B C F S W E ∧ Homogeneous s C F W E ∧
    ColourAutos s C F W E ∧ FullClasses s N C W ∧ UpIso s W E g

theorem upward (h : Models s) : UpGraph s := by
  obtain ⟨N,B,C,F,S,W,E,b,ho,au⟩ := rich h
  obtain ⟨g,hg⟩ := upIso h b
  exact ⟨N,B,C,F,S,W,E,g,b,ho,au,fullClasses h b,hg⟩

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
def upSentence : Sentence UpGraph := by reify_fo

theorem up_closed : upSentence.form.Closed := by check_fo_closed
theorem pure_up_closed : (purify upSentence.form).Closed := purify_closed up_closed

theorem proved_upward : Proves ZFC upSentence.form := by
  apply complete
  intro X _ r hr v
  exact (upSentence.correct r v).mpr (upward hr)

theorem pure_upward : Proves PureZFC (purify upSentence.form) :=
  (pure_iff _).mpr proved_upward

end ZF.Ray
