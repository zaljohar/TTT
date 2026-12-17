import ZF.RamseyLimit

/-!
# Two consecutive windows with identical finite test vectors

The finite ambiguity lemma requires only a pair of consecutive windows.
We prove the stronger induction invariant that, for some tuple, a large
set of choices of the next entry preserves the colour of the window.
The induction is on the ambient model's natural numbers. It works for
every internally finite test set and every internal binary colouring.
-/
namespace ZF.Ramsey
open Stage Ultra TreeRec
variable {M : Type} {s : Str M} {N U n m F C : M}

theorem recurrent_zero (h : Models s) (hu : IsUltra s N U) (F : M) :
    Recurrent s N U F s.zero := by
  have none (i x) : ¬ Graph s s.zero i x := h.empty _
  have ht : Tuple s N s.zero s.zero :=
    ⟨fun z e => (h.empty z e).elim,fun i e => (h.empty i e).elim,
     fun _ _ _ e => (none _ _ e).elim,fun _ _ _ _ e => (none _ _ e).elim⟩
  intro C
  refine ⟨s.zero,N,ht,hu.1.1,fun k _ => ⟨s.zero,ht,?_,fun _ _ => Iff.rfl⟩⟩
  exact ⟨fun _ _ e => (none _ _ e).elim,fun _ _ e => (none _ _ e).elim,
    fun _ _ _ e => (h.empty _ e).elim⟩

theorem recurrent_step (h : Models s) (onat : Omega s N) (free : Free s N U)
    (hf : Finite s F) (hn : Num s n) (sn : Succ s n m) (ih : Recurrent s N U F n) :
    Recurrent s N U F m := by
  intro C
  have uf := free.1
  have meet := uf.1.2.2.2.2
  obtain ⟨D,ld⟩ := limit_exists h N U n F C
  obtain ⟨t,A,ht,ha,hA⟩ := ih D
  obtain ⟨B,hb,hB⟩ := approx h uf hf ld ht
  obtain ⟨K,hK,ka,kb⟩ := meet _ _ ha hb
  obtain ⟨k,hk⟩ := uf.1.2.2.1 _ hK
  have kn := uf.1.2.1 _ hK k hk
  obtain ⟨u,hu,sl,same⟩ := hA k (ka _ hk)
  obtain ⟨v,hv⟩ := h.adjoin t (s.pair n k)
  have tv := Tuple.append h hn sn ht kn sl.1 hv
  obtain ⟨Y,hy,hY⟩ := approx h uf hf ld hu
  obtain ⟨Z,hz,hZ⟩ := free.2.1 k kn
  obtain ⟨L,hL,ly,lz⟩ := meet _ _ hy hz
  refine ⟨v,L,tv,hL,fun l hl => ?_⟩
  obtain ⟨ln,kl⟩ := (hZ l).mp (lz _ hl)
  have nl := (onat l).mp ln
  have bl : Beyond s u l := by
    intro i x e
    rcases sl.2.1 _ _ e with eq|lt
    · exact eq.symm ▸ kl
    · exact (numGood h nl).1 _ _ kl lt
  obtain ⟨w,hw⟩ := h.adjoin u (s.pair n l)
  refine ⟨w,Tuple.append h hn sn hu ln bl hw,
    Slide.append h hn sn ht hu sl hv hw nl kl,fun p hp => ?_⟩
  exact (Approx.agree h hB (kb _ hk) hv p hp).symm.trans
    ((same p hp).trans (Approx.agree h hY (ly _ hl) hw p hp))

theorem recurrent (h : Models s) (onat : Omega s N) (free : Free s N U)
    (hf : Finite s F) (hn : Num s n) : Recurrent s N U F n := by
  obtain ⟨I,hI⟩ : ∃ I, ∀ i, s.mem i I ↔ s.mem i N ∧ Recurrent s N U F i := by
    separate_fo h
  have ind : Ind s I := by
    refine ⟨(hI _).mpr ⟨(onat _).mpr (numZero s),recurrent_zero h free.1 F⟩,?_⟩
    intro i hi
    obtain ⟨ni,ih⟩ := (hI _).mp hi
    obtain ⟨j,sj⟩ := h.adjoin i i
    have numi := (onat _).mp ni
    exact ⟨j,(hI _).mpr ⟨(onat _).mpr (succNum h numi sj),
      recurrent_step h onat free hf numi sj ih⟩,sj⟩
  exact ((hI _).mp (hn I ind)).2

/-- One length-(n+1) increasing tuple v with equal test vectors on
its first n entries t and its last n entries u. -/
def Collision (s : Str M) (N F n C : M) :=
  ∃ m t u k v, Succ s n m ∧ Tuple s N m v ∧ Tuple s N n t ∧ Tuple s N n u ∧
    Append s n t k v ∧ Slide s n t k u ∧ Same s F C t u

def FiniteAmbiguity (s : Str M) :=
  ∀ N F n C, Omega s N → Finite s F → Num s n → Collision s N F n C

theorem ambiguity (h : Models s) : FiniteAmbiguity s := by
  intro N F n C onat hf hn
  obtain ⟨N',U,hn',free⟩ := Ultra.free h
  obtain rfl := h.ext (fun i => (hn' i).trans (onat i).symm)
  obtain ⟨t,A,ht,ha,hA⟩ := recurrent h onat free hf hn C
  obtain ⟨k,hk⟩ := free.1.1.2.2.1 _ ha
  obtain ⟨u,hu,sl,same⟩ := hA k hk
  obtain ⟨m,sn⟩ := h.adjoin n n
  obtain ⟨v,hv⟩ := h.adjoin t (s.pair n k)
  exact ⟨m,t,u,k,v,sn,Tuple.append h hn sn ht (free.1.1.2.1 _ ha k hk) sl.1 hv,
    ht,hu,hv,sl,same⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def ambiguitySentence : Sentence FiniteAmbiguity := by reify_fo
theorem ambiguity_closed : ambiguitySentence.form.Closed := by check_fo_closed
def Ambiguity := purify ambiguitySentence.form
theorem ambiguity_pure_closed : PureForm Ambiguity ∧ Ambiguity.Closed :=
  ⟨purify_pure _,purify_closed ambiguity_closed⟩

theorem pure_ambiguity : Proves PureZFC Ambiguity := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ r h v
  exact (ambiguitySentence.correct r v).mpr (ambiguity h)

end ZF.Ramsey
