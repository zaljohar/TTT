import ZF.CountUpper

/-!
# Upper bounds for supported ranks and their orbit sets

The ambient cardinal parameters are represented by sets admitting
pair codes. Power Set supplies the next parameter. The two conclusions
are separate because the carrier estimate only needs the power bound,
whereas the orbit estimate must count colours in the next ball as well.
-/
namespace ZF.Orbit
open Tower Stage Ray
variable {M : Type} (s : Str M)

def UpperSpec := ∀ N L C D J W E G A S X f H,
  Built s N L C D J W E → Automorphisms s W E G A → Supports s G W A S →
  Tail s W X → Tower.Sequence s G S X A f → Balls s W X H →
  (∀ i K, Num s i → Graph s L i K → Embeds s K W) ∧
  (∀ O V K, Classes s G X A O →
    (∀ x c, s.mem x X → Col s x c → s.mem c V) → Embeds s V K → Embeds s O K) ∧
  ∀ n j Y B Z B' O K P,
    Num s n → Succ s n j → Tower.value s f n Y B → Tower.value s f j Z B' →
    Classes s G Y B O → Pairable s K → (∀ z, s.mem z P ↔ Tower.Sub s z K) → Embeds s O K →
    (∀ F T, Tower.Fin s W F → SupportedPart s G Z B' F T → Embeds s T P) ∧
    (Embeds s P W → Embeds s Z W) ∧
    ∀ U V O', Graph s H j U → Classes s G Z B' O' → Pairable s P →
      (∀ x c, s.mem x U → Col s x c → s.mem c V) → Embeds s V P → Embeds s O' P

theorem upper {s : Str M} (h : Models s) : UpperSpec s := by
  intro N L C D J W E G A S X f H b ag ss t sf a
  refine ⟨fun _ _ ni gr => beth_to_vertices h b ni gr,
    fun _ _ _ cl vi em => base_upper h b ag t sf cl vi em,?_⟩
  intro n j Y B Z B' O K P nn sj vx vy cl pk pw em
  exact ⟨fun _ _ ff part => support_upper h b ag ss t sf a nn sj vx vy cl pk pw em ff part,
    carrier_upper h b ag ss t sf a nn sj vx vy cl pk pw em,
    fun _ _ _ hu cl' pp vi ec => step_upper h b ag ss t sf a nn sj vx vy hu cl cl' pk pp pw em vi ec⟩

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def upperSentence : Sentence UpperSpec := by reify_fo
theorem pure_upper_closed : (purify upperSentence.form).Closed := by
  apply purify_closed
  check_fo_closed

theorem pure_upper : Proves PureZFC (purify upperSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro M _ r h v
  exact (upperSentence.correct _ _).mpr (upper h)

end ZF.Orbit
