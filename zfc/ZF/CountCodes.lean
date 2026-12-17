import ZF.CountCodesStep
import ZF.RadiusAction

/-! Simultaneous induction over all internal ranks of the tower. -/
namespace ZF.Orbit
open Stage Ray

variable {M : Type} {s : Str M} {N L C D J W E G A S X f H n U Y B : M}

theorem finitecodes (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (ss : Tower.Supports s G W A S)
    (t : Tail s W X) (sf : Tower.Sequence s G S X A f) (a : Balls s W X H)
    (nn : Num s n) (hu : Graph s H n U) (vy : Tower.value s f n Y B) :
    (∃ R, EmbCode s G W A U Y B R) ∧ (n ≠ s.zero → HasCodes s G W A U Y B) := by
  obtain ⟨I,hi⟩ : ∃ I, ∀ i, s.mem i I ↔ s.mem i N ∧
      ∃ V Z K, Graph s H i V ∧ Tower.value s f i Z K ∧
        (∃ R, EmbCode s G W A V Z K R) ∧ (i ≠ s.zero → HasCodes s G W A V Z K) := by
    separate_fo h
  suffices s.mem n I by
    obtain ⟨_,V,Z,K,hv,vz,tr⟩ := (hi _).mp this
    obtain ⟨rfl,rfl⟩ := eqValue h sf nn vy vz
    obtain ⟨p,hp⟩ := a.2.1 _ nn
    obtain rfl := ((hp _).mp hu).trans ((hp _).mp hv).symm
    exact tr
  apply nn
  refine ⟨(hi _).mpr ⟨(b.omega _).mpr (numZero s),X,X,A,(a.2.2.1 _).mpr rfl,
    (sf.1.2.2.1 _).mpr rfl,base_code h (t.inv h b ag),fun no => (no rfl).elim⟩,?_⟩
  intro i im
  obtain ⟨in',P,Q,K,gp,vq,⟨R,ec⟩,_⟩ := (hi _).mp im
  have ni := (b.omega _).mp in'
  obtain ⟨j,sj⟩ := h.adjoin i i
  have nj := succNum h ni sj
  obtain ⟨P',hp'⟩ := a.2.1 _ nj
  have gp' := (hp' _).mpr rfl
  obtain ⟨Q',K',vq',_⟩ := sf.2.1 _ nj
  have w := (a.2.2.2 _ _ _ _ ni sj gp).mp gp'
  have ac := (rankFacts h ss t sf ni vq).1
  have nx := Tower.succession h sf.1 ni sj vq vq'
  have tu := a.tail h b t ni gp
  have iv := tu.inv h b ag
  have jv := (a.tail h b t nj gp').inv h b ag
  have sp := spot_next h b tu w
  exact ⟨j,(hi _).mpr ⟨(b.omega _).mpr nj,P',Q',K',gp',vq',
    next_code h ag iv jv ac ss nx ec sp,fun _ => codes_step h ag iv jv ac ss nx ec sp⟩,sj⟩

def CodesSpec (s : Str M) :=
  ∀ N L C D J W E G A S X f H n U Y B, Built s N L C D J W E → Automorphisms s W E G A →
    Tower.Supports s G W A S → Tail s W X → Tower.Sequence s G S X A f →
    Balls s W X H → Num s n → Graph s H n U → Tower.value s f n Y B →
    (∃ R, EmbCode s G W A U Y B R) ∧ (n ≠ s.zero → HasCodes s G W A U Y B)

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
def codesSentence : Sentence CodesSpec := by reify_fo
theorem pure_codes_closed : (purify codesSentence.form).Closed := by
  apply purify_closed
  check_fo_closed

theorem pure_codes : Proves PureZFC (purify codesSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro M _ r h v
  apply (codesSentence.correct _ _).mpr
  intro N L C D J W E G A S X f H n U Y B b ag ss t sf a nn hu vy
  exact finitecodes h b ag ss t sf a nn hu vy
end ZF.Orbit
