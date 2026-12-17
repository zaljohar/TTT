import ZF.RamseyFinite

/-!
# One ultrafilter making all bounded tests ambiguous

The index set is the set of increasing selections. For a finite subset of
the test set, take the event that the selection and its one-place tail
give the same answer on all those tests. Finite ambiguity makes the
generated filter proper, so the ultrafilter extension lemma applies.
-/
namespace ZF.Ramsey
open Stage Ultra TreeRec
variable {M : Type} (s : Str M)

def Selections (N I : M) := ∀ f, s.mem f I ↔ Tuple s N N f

def Success (N F P f : M) := ∃ g, Tuple s N N g ∧ Follows s N f g ∧ Same s F P f g

def Generated (N T P I A : M) := Sub s A I ∧
  ∃ F, Finite s F ∧ Sub s F T ∧ ∀ f, s.mem f I → Success s N F P f → s.mem f A

def Ambiguous (N T P I U : M) :=
  Selections s N I ∧ IsUltra s I U ∧
    ∀ F, Finite s F → Sub s F T →
      ∃ A, s.mem A U ∧ ∀ f, s.mem f A ↔ s.mem f I ∧ Success s N F P f

def AllTests := ∀ N T P, Omega s N → Bounded s N T P → ∃ I U, Ambiguous s N T P I U

variable {s} {N T P I F G f : M}

theorem selections (h : Models s) (N : M) : ∃ I, Selections s N I := by
  obtain ⟨B,hB⟩ := pairBox h N N
  obtain ⟨A,hA⟩ := h.power B
  obtain ⟨I,hI⟩ : ∃ I, ∀ f, s.mem f I ↔ s.mem f A ∧ Tuple s N N f := by separate_fo h
  refine ⟨I,fun f => (hI f).trans ⟨And.right,fun tf => ⟨(hA _).mpr ?_,tf⟩⟩⟩
  intro z e
  obtain ⟨i,x,ni,nx,rfl⟩ := tf.1 _ e
  exact hB _ _ ni nx

theorem Success.restrict (fg : Sub s F G) (sg : Success s N G P f) : Success s N F P f := by
  obtain ⟨g,tg,fol,same⟩ := sg
  exact ⟨g,tg,fol,fun p hp => same p (fg _ hp)⟩

theorem proper (h : Models s) (onat : Omega s N) (bd : Bounded s N T P)
    (si : Selections s N I) :
    ∃ V, Proper s I V ∧ ∀ A, s.mem A V ↔ Generated s N T P I A := by
  obtain ⟨W,hW⟩ := h.power I
  obtain ⟨V,hV⟩ : ∃ V, ∀ A, s.mem A V ↔ s.mem A W ∧ Generated s N T P I A := by
    separate_fo h
  have gen (A) : s.mem A V ↔ Generated s N T P I A :=
    (hV A).trans ⟨And.right,fun ga => ⟨(hW _).mpr ga.1,ga⟩⟩
  refine ⟨V,⟨?_,fun A ha => ((gen A).mp ha).1,?_,?_,?_⟩,gen⟩
  · exact (gen _).mpr ⟨fun _ => id,s.zero,finite_empty s,
      fun p e => (h.empty p e).elim,fun _ hf _ => hf⟩
  · intro A ha
    obtain ⟨_,F,hf,ft,cover⟩ := (gen _).mp ha
    obtain ⟨n,nn,loc⟩ := common_bound h hf ft bd
    obtain ⟨f,g,tf,tg,fol,same⟩ := tests h N F n P onat hf nn loc
    exact ⟨f,cover f ((si f).mpr tf) ⟨g,tg,fol,same⟩⟩
  · intro A B ha ab bi
    obtain ⟨_,F,hf,ft,cover⟩ := (gen _).mp ha
    exact (gen _).mpr ⟨bi,F,hf,ft,fun f fi sf => ab f (cover f fi sf)⟩
  · intro A B ha hb
    obtain ⟨ai,F,hf,ft,cA⟩ := (gen _).mp ha
    obtain ⟨_,G,hg,gt,cB⟩ := (gen _).mp hb
    obtain ⟨Z,hZ⟩ := h.binUnion F G
    obtain ⟨C,hC⟩ := intersection h A B
    have ca : Sub s C A := fun _ e => ((hC _).mp e).1
    have cb : Sub s C B := fun _ e => ((hC _).mp e).2
    refine ⟨C,(gen _).mpr ⟨fun f e => ai _ (ca f e),Z,Finite.union h hf hg hZ,
      fun z e => ((hZ _).mp e).elim (ft z) (gt z),?_⟩,ca,cb⟩
    intro f fi sf
    exact (hC _).mpr ⟨cA f fi (Success.restrict (fun _ e => (hZ _).mpr (.inl e)) sf),
      cB f fi (Success.restrict (fun _ e => (hZ _).mpr (.inr e)) sf)⟩

theorem all_tests (h : Models s) : AllTests s := by
  intro N T P onat bd
  obtain ⟨I,si⟩ := selections h N
  obtain ⟨V,pv,gen⟩ := proper h onat bd si
  obtain ⟨U,hu,vu⟩ := Ultra.extend h I V pv
  refine ⟨I,U,si,hu,fun F hf ft => ?_⟩
  obtain ⟨A,hA⟩ : ∃ A, ∀ f, s.mem f A ↔ s.mem f I ∧ Success s N F P f := by separate_fo h
  exact ⟨A,vu _ ((gen _).mpr ⟨fun f e => ((hA f).mp e).1,F,hf,ft,
    fun f fi sf => (hA f).mpr ⟨fi,sf⟩⟩),hA⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def allTestsSentence : Sentence AllTests := by reify_fo
theorem all_tests_closed : allTestsSentence.form.Closed := by check_fo_closed
def AmbiguityFilter := purify allTestsSentence.form
theorem filter_pure_closed : PureForm AmbiguityFilter ∧ AmbiguityFilter.Closed :=
  ⟨purify_pure _,purify_closed all_tests_closed⟩

theorem pure_ambiguity_filter : Proves PureZFC AmbiguityFilter := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ r h v
  exact (allTestsSentence.correct r v).mpr (all_tests h)

end ZF.Ramsey
