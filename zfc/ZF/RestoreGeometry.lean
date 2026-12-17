import ZF.RestoreDisplacements
import ZF.RestoreEstimates
import ZF.RadiusForward

/-! The canonical shifts are powers of one fixed upward graph
isomorphism. At a gap the displacement on each ray is counted twice
with different lists. The partition identities show it is the same. -/
namespace ZF.Restore
open Stage Tower
variable {M : Type} (s : Str M)

def TranslationLaw (N W E σ : M) :=
  ∀ P p U V X Y n, Ray.Slide s W σ P p → Profile s N P →
    Profile s N U → Profile s N V → Region s W U X → Region s W V Y →
    Num s n → (∀ i a d b, Num s i → Graph s U i a → Graph s P i d → Graph s V i b →
      Ray.Plus s a d b ∧ (d ≠ s.zero → Up s a n)) → Translate s W E X Y n p

variable {s} {N L C F J W E σ : M}

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem geometryFromLaw (h : Models s) (b : Ray.Built s N L C F J W E)
    (us : Ray.UpIso s W E σ) (tl : TranslationLaw s N W E σ) (K : M) :
    ∃ V, Shifts s N W E K V := by
  have om : Omega s N := b.omega
  obtain ⟨V,v⟩ := marks h om W σ
  refine ⟨V,?_,?_,?_⟩
  · intro I a _ _ _ _ _ fi _ _
    obtain ⟨P,dp⟩ := distance h N I
    obtain ⟨p,sp⟩ := Ray.slide h b us (dp.profile h om)
    exact ⟨p,(v _ _ _ fi).mpr ⟨P,dp,sp⟩⟩
  · intro I a X R Y T p na fi sx sy mp
    obtain ⟨P,dp,sp⟩ := (v _ _ _ fi).mp mp
    obtain ⟨U,cu,ru,_⟩ := sx
    obtain ⟨Q,cq,rq,_⟩ := sy
    exact tl _ _ _ _ _ _ _ sp (dp.profile h om) (profile h om cu) (profile h om cq)
      ru rq na (fun _ _ _ _ => toAll h om fi na cu dp cq)
  · intro a b' n D J I X R Y T Z H d q ok sn fj cd ci sx sy _ md mq
    have fd := cutFull h (full h om ok.2.1) ok cd
    have fi := cutFull h fj ok ci
    obtain ⟨P,dp,sp⟩ := (v _ _ _ fj).mp mq
    obtain ⟨Q,dq,sq⟩ := (v _ _ _ fd).mp md
    obtain ⟨U,cu,ru,_⟩ := sx
    obtain ⟨M',cm,rm,_⟩ := sy
    obtain ⟨O,dO⟩ := distance h N I
    obtain ⟨r,sr⟩ := Ray.slide h b us (dO.profile h om)
    refine ⟨tl _ _ _ _ _ _ _ sp (dp.profile h om) (profile h om cu) (profile h om cm)
      ru rm (succNum h ok.1 sn) (fun _ _ _ _ => toCut h fj ok sn ci cd cu dp cm),
      r,(v _ _ _ fi).mpr ⟨O,dO,sr⟩,?_⟩
    exact Ray.follow h b us (dp.profile h om) (dq.profile h om) (dO.profile h om) sp sq sr
      (fun _ _ _ _ => sumDisplacements h om fj ci cd dp dq dO) X Y Z

end ZF.Restore
