import ZF.RadiusTranslate
import ZF.RadiusView

/-! First-order local transport and the common forward translation. -/
namespace ZF.Ray
open Stage
variable {M : Type} (s : Str M)

def TransportSpec :=
  ∀ N L C D J W E σ G A S P, Built s N L C D J W E → UpIso s W E σ →
    Automorphisms s W E G A → Tower.Supports s G W A S → Tower.Profile s N P →
    ∃ p, Slide s W σ P p ∧ Forward s W E p ∧
    (∀ U V X Y F T n, Tower.Profile s N U → Tower.Profile s N V →
      Tower.Region s W U X → Tower.Region s W V Y → Tower.Sequence s G S X A F →
      Tower.Sequence s G S Y A T → Num s n → Delta s U P V n →
      ∃ H K q R R', Balls s W X H ∧ Balls s W Y K ∧ Reverse s p q ∧
        Matches s H K p q n ∧ Path s G W H K p q F T R R' n) ∧
    ∀ U V X B Y B' X' M' Y' O f f',
      Local s G W U X B → Local s G W V X' M' →
      Travel s G W U p X B Y B' f → Travel s G W V p X' M' Y' O f' →
      Shared s G X B Y B' f X' M' Y' O f'

theorem transport {s : Str M} (h : Models s) : TransportSpec s := by
  intro N L C D J W E σ G A S P b us ag ss pr
  obtain ⟨p,sp⟩ := slide h b us pr
  have fw := forward h b us sp pr
  refine ⟨p,sp,fw,?_,fun _ _ _ _ _ _ _ _ _ _ _ _ => shared h b ag fw⟩
  intro U V X Y F T n pu pv ru rv sf st nn de
  obtain ⟨_,H,K,q,a,c,r,mt⟩ := translate h b us sp pr pu pv ru rv nn de
  obtain ⟨R,R',tr⟩ := path h b ag ss (regionTail h ru) (regionTail h rv)
    a c sf st fw.1 r nn mt
  exact ⟨H,K,q,R,R',a,c,r,mt,tr⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

def transportSentence : Sentence TransportSpec := by reify_fo

theorem pure_transport_closed : (purify transportSentence.form).Closed := by
  apply purify_closed
  check_fo_closed

theorem pure_transport : Proves PureZFC (purify transportSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro M _ r h v
  exact (transportSentence.correct _ _).mpr (transport h)

end ZF.Ray
