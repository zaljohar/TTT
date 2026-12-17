import ZF.CardinalSelect
import ZF.TowerGraph

/-!
# Common carrier for the internal graph towers

A single internally chosen table works simultaneously for all profiles.
The base carrier of every profile has the cardinality of W. For every
higher rank the sole remaining *cardinality* obligation is an embedding
of the rank into W. This file leaves that upper estimate explicit.
It does not assert equivariance of the coordinate bijections.
-/
namespace ZF.Tower
open Stage Ray

variable {M : Type} (s : Str M)

def UpperBound (W f : M) : Prop :=
  ∀ n, Num s n → ∀ Y B, value s f n Y B → Embeds s Y W

def AllSelected (W f L : M) : Prop :=
  ∀ n, Num s n → ∀ Y B, value s f n Y B → Selected s W L Y

/-- Supply an upper bound for any one rank to use its coordinate map.
A uniform upper bound gives all the coordinate maps of that profile. -/
def CommonRanks (N W G A S K L : M) : Prop :=
  ∀ P, Profile s N P → ∃ X f, Region s W P X ∧ Graph s K X f ∧
    Sequence s G S X A f ∧ Selected s W L X ∧
    (∀ n, Num s n → ∀ Y B, value s f n Y B →
      (Selected s W L Y ↔ Embeds s Y W)) ∧
    (AllSelected s W f L ↔ UpperBound s W f)

def CommonSpec : Prop :=
  ∀ N W G A S K, Profiles s N W G A S K → ∃ L, CommonRanks s N W G A S K L

def GraphCommon : Prop :=
  ∃ N B C F D W E g G A S K L,
    Built s N B C F D W E ∧ Homogeneous s C F W E ∧ ColourAutos s C F W E ∧
    FullClasses s N C W ∧ UpIso s W E g ∧ Automorphisms s W E G A ∧
    Permutations s G W A ∧ Family s G W A S K ∧ CommonRanks s N W G A S K L

variable {s}

theorem commonRanks (h : Models s) : CommonSpec s := by
  intro N W G A S K prof
  obtain ⟨Z,hz⟩ := Select.carriers h K
  obtain ⟨L,sel⟩ := Select.coordinates h W Z
  refine ⟨L,fun P hp => ?_⟩
  obtain ⟨X,f,reg,xf,it,low⟩ := prof P hp
  obtain ⟨xz,levels⟩ := hz X f xf
  have vx : value s f s.zero X A := (it.1.2.2.1 _).mpr rfl
  have lx := low _ (numZero s) _ _ vx
  have ux : Embeds s X W :=
    Select.subset_embed h (fun _ h' => ((reg _).mp h').1)
  have rank (n) (hn : Num s n) (Y B) (v : value s f n Y B) :
      Selected s W L Y ↔ Embeds s Y W :=
    ⟨Select.selected_upper h,sel _ (levels n Y B v) (low n hn Y B v)⟩
  exact ⟨X,f,reg,xf,it,sel X xz lx ux,rank,
    fun all n hn Y B v => (rank n hn Y B v).mp (all n hn Y B v),
    fun up n hn Y B v => (rank n hn Y B v).mpr (up n hn Y B v)⟩

theorem graphCommon (h : Models s) : GraphCommon s := by
  obtain ⟨N,B,C,F,D,W,E,g,G,A,S,K,bl,ho,ca,fc,up,ag,perm,fam,prof⟩ := graphTowers h
  obtain ⟨L,common⟩ := commonRanks h N W G A S K prof
  exact ⟨N,B,C,F,D,W,E,g,G,A,S,K,L,bl,ho,ca,fc,up,ag,perm,fam,common⟩

set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def commonSentence : Sentence CommonSpec := by reify_fo
def graphCommonSentence : Sentence GraphCommon := by reify_fo
theorem common_closed : commonSentence.form.Closed := by check_fo_closed
theorem graph_common_closed : graphCommonSentence.form.Closed := by check_fo_closed

theorem pure_common_ranks : Proves PureZFC (purify commonSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro U _ r hr v
  exact (commonSentence.correct _ _).mpr (commonRanks hr)

theorem pure_graph_common : Proves PureZFC (purify graphCommonSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro U _ r hr v
  exact (graphCommonSentence.correct _ _).mpr (graphCommon hr)

theorem pure_graph_common_closed : (purify graphCommonSentence.form).Closed :=
  purify_closed graph_common_closed

end ZF.Tower
