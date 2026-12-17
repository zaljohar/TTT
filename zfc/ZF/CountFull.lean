import ZF.CountCodes

/-! Assemble the full finite-support map as an internal set of pairs. -/
namespace ZF.Orbit
open Stage Tower Ray
variable {M : Type} (s : Str M)

def FinMap (G W B V Y C Q : M) :=
  (∀ F, Tower.Fin s W F → Tower.Sub s F V → ∃ z, s.mem z Y ∧ Graph s Q F z) ∧
  (∀ t, s.mem t Q → ∃ F z, t = s.pair F z ∧ Tower.Fin s W F ∧ Tower.Sub s F V ∧ s.mem z Y) ∧
  ∀ F T z w, Graph s Q F z → Graph s Q T w →
    (F = T ↔ z = w) ∧ ∀ g, s.mem g G → (Carries s W B g F T ↔ act s C g z w)

variable {s} {N L D J R W E G B X A U V Y C S f n H : M}

theorem assemble_codes (h : Models s) (ag : Automorphisms s W E G B)
    (iv : Invariant s G W B U) (jv : Invariant s G W B V)
    (ac : Action s G S X A) (ss : Supports s G W B S)
    (nx : Tower.Next s G S X A Y C) (ec : EmbCode s G W B U X A R)
    (sp : Spot s W E U V) : ∃ Q, FinMap s G W B V Y C Q := by
  obtain ⟨P,hp⟩ := h.power W
  obtain ⟨D,hd⟩ := TreeRec.pairBox h P Y
  obtain ⟨Q,hq⟩ : ∃ Q, ∀ t, s.mem t Q ↔ s.mem t D ∧
    ∃ F z, t = s.pair F z ∧ Tower.Fin s W F ∧ Tower.Sub s F V ∧ s.mem z Y ∧
      Enc s U X R E F z := by separate_fo h
  have read (F z) (e : Graph s Q F z) :
      Tower.Fin s W F ∧ Tower.Sub s F V ∧ s.mem z Y ∧ Enc s U X R E F z := by
    obtain ⟨_,_,_,eq,d⟩ := (hq _).mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact d
  refine ⟨Q,?_,?_,?_⟩
  · intro F ff sf
    obtain ⟨z,en⟩ := enc_exists h U X R E F
    have hz := enc_mem h ag iv ac ss nx ec ff en
    exact ⟨z,hz,(hq _).mpr ⟨hd _ _ ((hp _).mpr ff.1) hz,F,z,rfl,ff,sf,hz,en⟩⟩
  · intro t ht
    obtain ⟨_,F,z,e,ff,sf,hz,_⟩ := (hq _).mp ht
    exact ⟨F,z,e,ff,sf,hz⟩
  · intro F T z w fz tw
    obtain ⟨ff,sf,hz,en⟩ := read _ _ fz
    obtain ⟨ft,st,hw,em⟩ := read _ _ tw
    constructor
    · constructor
      · rintro rfl
        exact h.ext fun x => (en x).trans (em x).symm
      · rintro rfl
        exact h.ext fun x => ⟨fun fx => (enc_char ec sp ft em (sf _ fx)).mpr
          ((enc_char ec sp ff en (sf _ fx)).mp fx),fun tx =>
          (enc_char ec sp ff en (st _ tx)).mpr ((enc_char ec sp ft em (st _ tx)).mp tx)⟩
    · intro g hg
      exact Iff.trans ⟨enc_carries h ag hg iv (ac.1 _ hg) ec ff ft en em,
        enc_reflect h ag hg iv jv ec sp ff ft sf st en em⟩ (transfer h nx.2 hg hz hw).symm

def FullFiniteCodes (s : Str M) :=
  ∀ N L C D J W E G A S X f H n U Y B, Built s N L C D J W E →
    Automorphisms s W E G A → Supports s G W A S → Tail s W X → Tower.Sequence s G S X A f →
    Balls s W X H → Num s n → Graph s H n U → Tower.value s f n Y B →
    n ≠ s.zero → ∃ Q, FinMap s G W A U Y B Q

theorem full_finitecodes (h : Models s) : FullFiniteCodes s := by
  intro N L C D J W E G A S X f H n U Y B b ag ss t sf a nn hu vy nz
  obtain ⟨i,ni,sj⟩ := (splitNum h nn).resolve_left nz
  obtain ⟨V,hv⟩ := a.2.1 _ ni
  have iv := (hv _).mpr rfl
  obtain ⟨Z,K,vz,_⟩ := sf.2.1 _ ni
  obtain ⟨R,ec⟩ := (finitecodes h b ag ss t sf a ni iv vz).1
  have tv := a.tail h b t ni iv
  have w := (a.2.2.2 _ _ _ _ ni sj iv).mp hu
  exact assemble_codes h ag (tv.inv h b ag) ((a.tail h b t nn hu).inv h b ag)
    (rankFacts h ss t sf ni vz).1 ss (Tower.succession h sf.1 ni sj vz vy)
    ec (spot_next h b tv w)

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def fullCodesSentence : Sentence FullFiniteCodes := by reify_fo
theorem pure_full_codes_closed : (purify fullCodesSentence.form).Closed := by
  apply purify_closed
  check_fo_closed

theorem pure_full_codes : Proves PureZFC (purify fullCodesSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro M _ r h v
  exact (fullCodesSentence.correct _ _).mpr (full_finitecodes h)

end ZF.Orbit
