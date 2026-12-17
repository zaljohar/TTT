import ZF.UltraFilter
import ZF.TheoryNat
import ZF.TheoryPure
import ZF.QuoteClosed

/-!
Ordinary first-order ZFC proves both the ultrafilter extension lemma and
the existence of a free ultrafilter on its natural numbers. The witness
is internal to the model. In particular, comparisons and tails use its
membership order rather than an externally enumerated initial segment.
-/
namespace ZF.Ultra
open TreeRec Stage
variable {M : Type} (s : Str M)

def Omega (I : M) := ∀ i, s.mem i I ↔ Num s i
def Tail (I i A : M) := ∀ x, s.mem x A ↔ s.mem x I ∧ s.mem i x

def Eventually (I A : M) :=
  ∃ i, s.mem i I ∧ ∀ x, s.mem x I → s.mem i x → s.mem x A

def Free (I u : M) :=
  IsUltra s I u ∧
  (∀ i, s.mem i I → ∃ A, s.mem A u ∧ Tail s I i A) ∧
  (∀ i, s.mem i I → ∃ A, s.mem A u ∧ ¬ s.mem i A)

def FreeOnOmega := ∃ I u, Omega s I ∧ Free s I u

variable {s} {I : M}

theorem tail_filter (h : Models s) (hI : Omega s I) :
    ∃ f, Proper s I f ∧ ∀ A, s.mem A f ↔ Sub s A I ∧ Eventually s I A := by
  obtain ⟨P,hP⟩ := h.power I
  obtain ⟨f,hf⟩ : ∃ f, ∀ A, s.mem A f ↔ s.mem A P ∧ Eventually s I A := by separate_fo h
  have eq (A) : s.mem A f ↔ Sub s A I ∧ Eventually s I A :=
    (hf A).trans (and_congr (hP A) Iff.rfl)
  refine ⟨f,⟨?_,fun _ ha => ((eq _).mp ha).1,?_,?_,?_⟩,eq⟩
  · exact (eq _).mpr ⟨sub_refl s I,s.zero,(hI _).mpr (numZero s),fun _ hx _ => hx⟩
  · intro A ha
    obtain ⟨_,i,hi,e⟩ := (eq _).mp ha
    obtain ⟨j,hj⟩ := h.adjoin i i
    exact ⟨j,e _ ((hI _).mpr (succNum h ((hI _).mp hi) hj)) (succMem hj)⟩
  · intro A B ha ab bi
    obtain ⟨_,i,hi,e⟩ := (eq _).mp ha
    exact (eq _).mpr ⟨bi,i,hi,fun x hx hi' => ab x (e x hx hi')⟩
  · intro A B ha hb
    obtain ⟨ai,i,hi,e⟩ := (eq _).mp ha
    obtain ⟨_,j,hj,r⟩ := (eq _).mp hb
    obtain ⟨C,hc⟩ := intersection h A B
    have ca : Sub s C A := fun _ hx => ((hc _).mp hx).1
    have cb : Sub s C B := fun _ hx => ((hc _).mp hx).2
    refine ⟨C,(eq _).mpr ⟨trans ca ai,?_⟩,ca,cb⟩
    have tr (x) (hx : s.mem x I) := (numGood h ((hI x).mp hx)).1
    rcases comparable h ((hI _).mp hi) ((hI _).mp hj) with hij|hji
    · exact ⟨j,hj,fun x hx hjx => (hc _).mpr
        ⟨e x hx (hij.elim (fun eq => eq.symm ▸ hjx) (tr x hx j i hjx)),r x hx hjx⟩⟩
    · exact ⟨i,hi,fun x hx hix => (hc _).mpr
        ⟨e x hx hix,r x hx (tr x hx i j hix hji)⟩⟩

theorem free (h : Models s) : FreeOnOmega s := by
  obtain ⟨N,hn⟩ := numbers h
  obtain ⟨f,pf,hf⟩ := tail_filter h hn
  obtain ⟨u,hu,sub⟩ := extend h N f pf
  have tails (i) (hi : s.mem i N) : ∃ A, s.mem A u ∧ Tail s N i A := by
    obtain ⟨A,ha⟩ : ∃ A, ∀ x, s.mem x A ↔ s.mem x N ∧ s.mem i x := by separate_fo h
    exact ⟨A,sub A ((hf _).mpr ⟨fun _ hx => ((ha _).mp hx).1,
      i,hi,fun x hx hix => (ha x).mpr ⟨hx,hix⟩⟩),ha⟩
  refine ⟨N,u,hn,hu,tails,fun i hi => ?_⟩
  obtain ⟨A,ha,ht⟩ := tails i hi
  exact ⟨A,ha,fun he => h.mem_irrefl i ((ht _).mp he).2⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def extensionSentence : Sentence Extension := by reify_fo
def freeSentence : Sentence FreeOnOmega := by reify_fo

theorem extension_closed : extensionSentence.form.Closed := by check_fo_closed
theorem free_closed : freeSentence.form.Closed := by check_fo_closed

def UltrafilterLemma := purify extensionSentence.form
def FreeUltrafilter := purify freeSentence.form

theorem extension_pure_closed : PureForm UltrafilterLemma ∧ UltrafilterLemma.Closed :=
  ⟨purify_pure _,purify_closed extension_closed⟩
theorem free_pure_closed : PureForm FreeUltrafilter ∧ FreeUltrafilter.Closed :=
  ⟨purify_pure _,purify_closed free_closed⟩

theorem pure_ultrafilter : Proves PureZFC UltrafilterLemma := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ r h v
  exact (extensionSentence.correct r v).mpr (extend h)

theorem pure_free : Proves PureZFC FreeUltrafilter := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ r h v
  exact (freeSentence.correct r v).mpr (free h)

end ZF.Ultra
