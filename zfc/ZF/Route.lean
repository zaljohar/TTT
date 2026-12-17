import ZF.FiniteChains
import ZF.GraphLaws
import ZF.Cardinal
import ZF.AllBounds

/-!
# Decomposing the reconstruction into two sentences

The two sentences Assembly and Transfer are separated here. ZF.Assembly and ZF.Transfer prove them.
They are explicitly retained on the left of implications. The direct
route in section 6 would also suffice with TTTModel → NFConsistency in
place of Transfer.
-/
namespace ZF.Code.Route
open Ray Stage
variable {M : Type} (s : Str M)

/-- Construction in sections 3 and 4. The carrier must be W.
The choice of E precedes both the selection and the length in Realizations.
All graph, rank and syntax data in this input are constructed below. -/
def Assemble :=
  ∀ H b f, TreeRec.Good s H → Canonical s H b → Ranks.Iso s b f →
  ∀ N L C F J W R g G A S K U,
    Built s N L C F J W R → Homogeneous s C F W R → ColourAutos s C F W R →
    FullClasses s N C W → UpIso s W R g → Automorphisms s W R G A →
    Tower.Permutations s G W A → Tower.Family s G W A S K →
    Tower.Profiles s N W G A S K → Incidence s C W R → FinExtend s W R G →
    Rigid s W G → NoPairs s N W G A S → Tower.CommonRanks s N W G A S K U →
    ∃ E, Realizations s b f W E

variable {s}

theorem assemble_chains (h : Models s) (build : Assemble s) : FiniteChains s := by
  obtain ⟨H,b,good,can,sy,ni,_⟩ := canonicalCodes h
  obtain ⟨f,iso⟩ := Ranks.iso h sy ni
  obtain ⟨N,L,C,F,J,W,R,g,G,A,S,K,bl,ho,ca,fc,up,ag,perm,fam,prof,inc,ext,rig,np⟩ := laws h
  obtain ⟨U,common⟩ := Tower.commonRanks h _ _ _ _ _ _ prof
  obtain ⟨E,real⟩ := build H b f good can iso N L C F J W R g G A S K U
    bl ho ca fc up ag perm fam prof inc ext rig np common
  obtain ⟨p,hp⟩ := (fc _ (bl.base (numZero s) (numZero s))).2
  obtain ⟨x,gx⟩ := hp.2.1 _ ((bl.omega _).mpr (numZero s))
  obtain ⟨i,y,_,_,hy,_⟩ := hp.1 _ gx
  exact ⟨H,b,f,W,E,good,can,iso,⟨y,hy⟩,real⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 22000000

def assemblySentence : Sentence Assemble := by reify_fo
theorem assembly_closed : assemblySentence.form.Closed := by check_fo_closed
def Assembly : Form := purify assemblySentence.form
def Transfer : Form := .imp TTTModel WitnessExistence

theorem assembly_sentence : PureForm Assembly ∧ Assembly.Closed :=
  ⟨purify_pure _,purify_closed assembly_closed⟩

theorem transfer_sentence : PureForm Transfer ∧ Transfer.Closed :=
  ⟨⟨purify_pure _,witness_is_sentence.1⟩,purify_closed tangled_closed,witness_is_sentence.2⟩

theorem pure_assembly_to_chains : Proves PureZFC (.imp Assembly FiniteRealization) := by
  apply (pure_iff (.imp assemblySentence.form finiteChainSentence.form)).mpr
  apply complete
  intro U _ r hr v e
  exact (finiteChainSentence.correct r v).mpr
    (assemble_chains hr ((assemblySentence.correct r v).mp e))

theorem pure_assembly_to_tangled : Proves PureZFC (.imp Assembly TTTModel) :=
  compose pure_assembly_to_chains pure_chains_to_tangled

/-- A derivation of the conditional, with both sentences in the object language. -/
theorem conditional : Proves PureZFC (.imp Assembly (.imp Transfer NFConsistency)) := by
  apply complete
  intro X _ r h v a t
  have typed := sound pure_assembly_to_tangled X r h v a
  exact sound pure_witnesses_to_consistency X r h v (t typed)

theorem conditional_traces : Proves PureZFC (.imp Assembly (.imp Transfer NoNFRefutation)) := by
  apply complete
  intro X _ r h v a t
  exact ((SetAx.evBic _ _).mp (sound pure_trace_equivalence X r h v)).mp
    (sound conditional X r h v a t)

theorem conditional_bounds : Proves PureZFC (.imp Assembly (.imp Transfer Finite.AllBounds)) := by
  apply complete
  intro X _ r h v a t
  exact ((SetAx.evBic _ _).mp (sound Finite.pure_all_bounds_equivalence X r h v)).mp
    (sound conditional X r h v a t)

theorem finite_conditional :
    ∃ A : List Form, (∀ q ∈ A, PureZFC q) ∧
      Proves (fun q => q ∈ A) (.imp Assembly (.imp Transfer NFConsistency)) :=
  conditional.finite_support

theorem of_inputs (a : Proves PureZFC Assembly) (t : Proves PureZFC Transfer) : Goal :=
  detach (detach conditional a) t

theorem via_direct (a : Proves PureZFC Assembly)
    (t : Proves PureZFC (.imp TTTModel NFConsistency)) : Goal :=
  detach t (detach pure_assembly_to_tangled a)

end ZF.Code.Route
