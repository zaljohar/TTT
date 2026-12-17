import ZF.CardPairPower

/-! A bounded set of visible colours embeds into the corresponding
finite beth stage. The two tags distinguish the base colours from the
additional colours. -/
namespace ZF.Orbit
open Tower Stage
variable {M : Type} (s : Str M)

def ColourCode (K p a b c w : M) :=
  ∃ i z d q, s.mem i K ∧ s.mem z K ∧ s.mem d K ∧ s.mem q K ∧
    ((c = Ray.Base s i z ∧ d = a) ∨ (c = Ray.Extra s i z ∧ d = b)) ∧
    act s p i z q ∧ act s p d q w

def LowColours (K V : M) := ∀ c, s.mem c V →
  ∃ i z, s.mem i K ∧ s.mem z K ∧ (c = Ray.Base s i z ∨ c = Ray.Extra s i z)

def VisibleBound (n V : M) := ∀ c i, s.mem c V → Ray.At s c i s.zero →
  i ≠ s.zero → ¬ Succ s s.zero i → Up s n i

variable {s} {N L C D J W E K V p a b c d w : M}

theorem ColourCode.distinct (pm : PairingMap s K p) (ne : a ≠ b)
    (hw : s.mem w K) (cw : ColourCode s K p a b c w) (dw : ColourCode s K p a b d w) :
    c = d := by
  obtain ⟨i,z,e,q,hi,hz,he,hq,tc,iz,eq⟩ := cw
  obtain ⟨j,y,f,r,hj,hy,hf,hr,td,jy,fr⟩ := dw
  obtain ⟨rfl,rfl⟩ := pm.2 _ _ _ _ _ he hq hf hr hw eq fr
  obtain ⟨rfl,rfl⟩ := pm.2 _ _ _ _ _ hi hz hj hy hq iz jy
  rcases tc with ⟨ec,ea⟩|⟨ec,eb⟩ <;> rcases td with ⟨ed,fa⟩|⟨ed,fb⟩
  · exact ec.trans ed.symm
  · exact (ne (ea.symm.trans fb)).elim
  · exact (ne (fa.symm.trans eb)).elim
  · exact ec.trans ed.symm

theorem embed_low (h : Models s) (pk : Pairable s K) (low : LowColours s K V) :
    Embeds s V K := by
  obtain ⟨⟨a,b,ha,hb,ne⟩,p,pm⟩ := pk
  obtain ⟨B,hB⟩ := TreeRec.pairBox h V K
  obtain ⟨f,hf⟩ : ∃ f, ∀ t, s.mem t f ↔ s.mem t B ∧
      ∃ c w, t = s.pair c w ∧ ColourCode s K p a b c w := by separate_fo h
  apply tags_embed h (f := f)
  · intro c hc
    obtain ⟨i,z,hi,hz,case⟩ := low _ hc
    obtain ⟨q,hq,iz⟩ := pm.1 _ _ hi hz
    have tag : ∃ d, s.mem d K ∧
        ((c = Ray.Base s i z ∧ d = a) ∨ (c = Ray.Extra s i z ∧ d = b)) :=
      case.elim (fun e => ⟨a,ha,.inl ⟨e,rfl⟩⟩) (fun e => ⟨b,hb,.inr ⟨e,rfl⟩⟩)
    obtain ⟨d,hd,tc⟩ := tag
    obtain ⟨w,hw,dq⟩ := pm.1 _ _ hd hq
    exact ⟨w,hw,(hf _).mpr ⟨hB _ _ hc hw,c,w,rfl,i,z,d,q,hi,hz,hd,hq,tc,iz,dq⟩⟩
  · have read (c w) (cw : Graph s f c w) : ColourCode s K p a b c w := by
      obtain ⟨_,d,u,eq,e⟩ := (hf _).mp cw
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
      exact e
    intro c d w _ _ hw cw dw
    exact ColourCode.distinct pm ne hw (read _ _ cw) (read _ _ dw)

theorem visible_embed (h : Models s) (b : Ray.Built s N L C D J W E)
    (n K V : M) (nn : Num s n) (nk : Graph s L n K)
    (bound : ∀ c i, s.mem c V → Ray.At s c i s.zero → i ≠ s.zero → ¬ Succ s s.zero i → Up s n i)
    (sub : Tower.Sub s V C) : Embeds s V K := by
  have earlier (i X) (le : Up s n i) (ix : Graph s L i X) : Tower.Sub s X K := by
    rcases le with eq|lt
    · subst i
      obtain ⟨Y,hy⟩ := b.powers.2.1 n nn
      have e := ((hy X).mp ix).trans ((hy K).mp nk).symm
      exact fun _ hx => e ▸ hx
    · exact (Beth.ascends h (Beth.num_tr h b.omega) b.powers n nn K nk).2 _ _ lt ix
  have natK := earlier s.zero N (numGood h nn).2.1 ((b.powers.2.2.1 _).mpr rfl)
  apply embed_low h (pairable_beth h b n K nn nk)
  intro c hc
  rcases (b.palette _).mp (sub _ hc) with ⟨i,k,ni,nk',eq⟩|⟨i,X,z,ni,lg,ix,zx,eq⟩
  · exact ⟨i,k,natK _ ni,natK _ nk',.inl eq⟩
  · obtain ⟨j,k,jk,ki⟩ := lg
    have nz : i ≠ s.zero := by intro e; subst i; exact h.empty _ ki
    have ns : ¬ Succ s s.zero i := by
      intro e
      rcases (e _).mp ki with no|eq'
      · exact h.empty _ no
      · subst k
        exact h.empty _ jk
    have le := bound _ _ hc (.inr ⟨rfl,z,eq⟩) nz ns
    exact ⟨i,z,natK _ ni,earlier i X le ix z zx,.inr eq⟩

def PairBounds (s : Str M) :=
  ∀ N L C D J W E, Ray.Built s N L C D J W E →
    ∀ n K, Num s n → Graph s L n K → Pairable s K ∧
      ∀ V, VisibleBound s n V → Tower.Sub s V C → Embeds s V K

theorem pair_bounds (h : Models s) : PairBounds s :=
  fun _ _ _ _ _ _ _ b n K nn nk => ⟨pairable_beth h b n K nn nk,
    fun V => visible_embed h b n K V nn nk⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
def pairSentence : Sentence PairBounds := by reify_fo
theorem pair_closed : pairSentence.form.Closed := by check_fo_closed
def PairBoundSentence := purify pairSentence.form
theorem pair_pure_closed : PureForm PairBoundSentence ∧ PairBoundSentence.Closed :=
  ⟨purify_pure _,purify_closed pair_closed⟩

theorem pure_pair_bounds : Proves PureZFC PairBoundSentence := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ r h v
  exact (pairSentence.correct r v).mpr (pair_bounds h)

end ZF.Orbit
