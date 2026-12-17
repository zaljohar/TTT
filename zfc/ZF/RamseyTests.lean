import ZF.RamseyStream

/-!
# Finite ambiguity for bounded tests on increasing selections

A test is a bit read from a table on selections. Only a common bound on
the inspected indices of the finite family is needed. The selected map
and its tail are increasing on all the natural numbers.
-/
namespace ZF.Ramsey
open Stage Ultra TreeRec
variable {M : Type} (s : Str M)

def Local (N F n P : M) :=
  ∀ f g, Tuple s N N f → Tuple s N N g → Prefix s n f g → Same s F P f g

def Selected (N F P : M) := ∃ f g, Tuple s N N f ∧ Tuple s N N g ∧
  Follows s N f g ∧ Same s F P f g

def TestAmbiguity := ∀ N F n P, Omega s N → Finite s F → Num s n →
  Local s N F n P → Selected s N F P

variable {s} {N U n m F P f g : M}

theorem tail (h : Models s) (onat : Omega s N) (tf : Tuple s N N f) :
    ∃ g, Tuple s N N g ∧ Follows s N f g := by
  obtain ⟨B,hB⟩ := pairBox h N N
  obtain ⟨g,hg⟩ : ∃ g, ∀ z, s.mem z g ↔ s.mem z B ∧
      ∃ i j x, z = s.pair i x ∧ s.mem i N ∧ Succ s i j ∧ Graph s f j x := by
    separate_fo h
  have spec (i x) : Graph s g i x ↔
      s.mem i N ∧ ∃ j, Succ s i j ∧ Graph s f j x := by
    constructor
    · intro e
      obtain ⟨_,i',j,y,eq,ni,sj,ey⟩ := (hg _).mp e
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
      exact ⟨ni,j,sj,ey⟩
    · rintro ⟨ni,j,sj,ex⟩
      exact (hg _).mpr ⟨hB _ _ ni (Tuple.entry h tf ex).2,i,j,x,rfl,ni,sj,ex⟩
  have fol : Follows s N f g := by
    intro i j x ni sj
    refine (spec i x).trans ⟨?_,fun e => ⟨ni,j,sj,e⟩⟩
    rintro ⟨_,k,sk,e⟩
    exact succEq h sk sj ▸ e
  refine ⟨g,⟨?_,?_,?_,?_⟩,fol⟩
  · intro z hz
    obtain ⟨_,i,j,x,eq,ni,_,ex⟩ := (hg _).mp hz
    exact ⟨i,x,ni,(Tuple.entry h tf ex).2,eq⟩
  · intro i ni
    obtain ⟨j,sj⟩ := h.adjoin i i
    obtain ⟨x,ex⟩ := tf.2.1 j ((onat _).mpr (succNum h ((onat _).mp ni) sj))
    exact ⟨x,(fol _ _ _ ni sj).mpr ex⟩
  · intro i x y ex ey
    obtain ⟨ni,j,sj,fx⟩ := (spec _ _).mp ex
    exact tf.2.2.1 _ _ _ fx ((fol _ _ _ ni sj).mp ey)
  · intro i j x y ex ey ij
    obtain ⟨_,p,sp,fx⟩ := (spec _ _).mp ex
    obtain ⟨nj,q,sq,fy⟩ := (spec _ _).mp ey
    exact tf.2.2.2 _ _ _ _ fx fy (promote sq ((numGood h ((onat _).mp nj)).2.2.1 i p ij sp))

theorem colours (h : Models s) (loc : Local s N F n P) :
    ∃ C, ∀ t f, Tuple s N n t → Tuple s N N f → Prefix s n t f →
      ∀ p, s.mem p F → (Graph s C t p ↔ Graph s P f p) := by
  obtain ⟨B,hB⟩ := pairBox h n N
  obtain ⟨T,hT⟩ := h.power B
  obtain ⟨A,hA⟩ := pairBox h T F
  obtain ⟨C,hC⟩ : ∃ C, ∀ z, s.mem z C ↔ s.mem z A ∧
      ∃ t p f, z = s.pair t p ∧ Tuple s N N f ∧ Prefix s n t f ∧ Graph s P f p := by
    separate_fo h
  refine ⟨C,fun t f ht hf pf p hp => ⟨?_,?_⟩⟩
  · intro e
    obtain ⟨_,t',p',g,eq,hg,pg,ep⟩ := (hC _).mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    have pgf : Prefix s n g f :=
      fun i x hi => (pg _ _ hi).symm.trans (pf i x hi)
    exact (loc g f hg hf pgf p hp).mp ep
  · intro e
    have tt : s.mem t T := by
      apply (hT _).mpr
      intro z hz
      obtain ⟨i,x,hi,hx,rfl⟩ := ht.1 _ hz
      exact hB i x hi hx
    exact (hC _).mpr ⟨hA _ _ tt hp,t,p,f,rfl,hf,pf,e⟩

theorem tests (h : Models s) : TestAmbiguity s := by
  intro N F n P onat hf hn loc
  obtain ⟨C,hC⟩ := colours h loc
  obtain ⟨m,t,u,k,v,sn,hv,ht,hu,ap,sl,same⟩ := ambiguity h N F n C onat hf hn
  obtain ⟨f,tf,pf⟩ := extend h onat hn sn hv
  obtain ⟨g,tg,fol⟩ := tail h onat tf
  have pt : Prefix s n t f := by
    intro i x hi
    have ne : i ≠ n := fun e => h.mem_irrefl n (e ▸ hi)
    rw [← pf i x ((sn _).mpr (.inl hi)),Append.entry h ap]
    simp [ne]
  have pu : Prefix s n u g := by
    intro i x hi
    obtain ⟨j,sj⟩ := h.adjoin i i
    have jm := promote sn ((numGood h hn).2.2.1 i j hi sj)
    exact (sl.2.2 i j x hi sj).trans ((Append.entry h ap j x).symm.trans
      ((pf j x jm).trans (fol i j x (lower h onat hn _ hi) sj).symm))
  refine ⟨f,g,tf,tg,fol,fun p hp => ?_⟩
  exact (hC t f ht tf pt p hp).symm.trans ((same p hp).trans (hC u g hu tg pu p hp))

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def testsSentence : Sentence TestAmbiguity := by reify_fo
theorem tests_closed : testsSentence.form.Closed := by check_fo_closed
def Tests := purify testsSentence.form
theorem tests_pure_closed : PureForm Tests ∧ Tests.Closed :=
  ⟨purify_pure _,purify_closed tests_closed⟩

theorem pure_tests : Proves PureZFC Tests := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ r h v
  exact (testsSentence.correct r v).mpr (tests h)

end ZF.Ramsey
