import ZF.Support
import ZF.TowerBridge
import ZF.TypedExistence

/-!
# One membership family for all selections

Ranks here are the natural numbers of the syntax coding. A selection is
itself a set of ordered pairs in the structure. Its successive values may
be arbitrarily far apart. Reindexing is total, including for a nonstandard
selection. The unshifted and shifted existence statements are distinct.
-/
namespace ZF.Code
open TreeRec
variable {M : Type} (s : Str M)

def Earlier (b i j : M) :=
  ∀ A, s.mem (su s i) A →
    (∀ k, (store s b).num k → s.mem k A → s.mem (su s k) A) → s.mem j A

def Selection (b r : M) : Prop :=
  (∀ z, s.mem z r → ∃ i j, (store s b).num i ∧ (store s b).num j ∧ z = c s i j) ∧
  (∀ i, (store s b).num i → ∃ j, (store s b).num j ∧ Iter.graph s r i j) ∧
  (∀ i j k, Iter.graph s r i j → Iter.graph s r i k → j = k) ∧
  (∀ i j k l, Iter.graph s r i k → Iter.graph s r j l → Earlier s b i j → Earlier s b k l)

def Reindex (b u E r B : M) : Prop :=
  ∀ i j k l x y, (store s b).num i → (store s b).num j →
    Iter.graph s r i k → Iter.graph s r j l →
    s.mem x u → s.mem y u → (Iter.edge s B i j x y ↔ Iter.edge s E k l x y)

def EveryChain (H b u E : M) :=
  ∀ r B, Selection s b r → Reindex s b u E r B → TypedRequirement s H b u B

def Charted : Prop :=
  ∃ H b u E, Good s H ∧ Canonical s H b ∧ (∃ x, s.mem x u) ∧
    ∀ r B, Selection s b r → Reindex s b u E r B → Tower.Charts s b u B

def Windowed : Prop :=
  ∃ H b u E, Good s H ∧ Canonical s H b ∧ (∃ x, s.mem x u) ∧
    ∀ r B, Selection s b r → Reindex s b u E r B → Support.Windows s b u B

def Tangled : Prop :=
  ∃ H b u E, Good s H ∧ Canonical s H b ∧ (∃ x, s.mem x u) ∧ EveryChain s H b u E

def ShiftTangled : Prop :=
  ∃ H b u E f, Good s H ∧ Canonical s H b ∧ (∃ x, s.mem x u) ∧
    EveryChain s H b u E ∧ Iter.Permutation s u f ∧ Iter.ShiftLaw s b u E f

def Reindexing : Prop :=
  ∀ H b u E, Syntax s (store s b) H →
    (∃ r, Selection s b r ∧ Reindex s b u E r E) ∧
    (∀ r, Selection s b r → ∃ B, Reindex s b u E r B)

variable {s} {H b r : M}

theorem identity_selection (h : Models s) (sy : Syntax s (store s b) H) (u E : M) :
    ∃ r, Selection s b r ∧ Reindex s b u E r E := by
  obtain ⟨A,box⟩ := pairBox h H H
  obtain ⟨r,hr⟩ : ∃ r, ∀ z, s.mem z r ↔ s.mem z A ∧
    ∃ i, (store s b).num i ∧ z = c s i i := by separate_fo h
  have same : ∀ i j, Iter.graph s r i j → i = j := by
    intro i j hij
    obtain ⟨_,k,_,e⟩ := (hr _).mp hij
    obtain ⟨a,d⟩ := h.pair_inj.mp e
    exact a.trans d.symm
  refine ⟨r,⟨?_,?_,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨_,i,hi,eq⟩ := (hr _).mp hz
    exact ⟨i,i,hi,hi,eq⟩
  · intro i hi
    have ih := sy.2.2.2.2.1 i hi
    exact ⟨i,hi,(hr _).mpr ⟨box i i ih ih,i,hi,rfl⟩⟩
  · exact fun i j k hij hik => (same i j hij).symm.trans (same i k hik)
  · intro i j k l hik hjl lt
    rwa [← same _ _ hik,← same _ _ hjl]
  · intro i j k l x y _ _ hik hjl _ _
    rw [← same _ _ hik,← same _ _ hjl]

theorem reindex_exists (h : Models s) (sy : Syntax s (store s b) H) (u E : M)
    (sel : Selection s b r) : ∃ B, Reindex s b u E r B := by
  obtain ⟨C,hC⟩ := pairBox h H H
  obtain ⟨D,hD⟩ := pairBox h u u
  obtain ⟨A,hA⟩ := pairBox h C D
  obtain ⟨B,hB⟩ : ∃ B, ∀ z, s.mem z B ↔ s.mem z A ∧
    ∃ i j k l x y, z = c s (c s i j) (c s x y) ∧
      Iter.graph s r i k ∧ Iter.graph s r j l ∧ Iter.edge s E k l x y := by separate_fo h
  refine ⟨B,?_⟩
  intro i j k l x y hi hj hik hjl hx hy
  refine (hB _).trans ⟨?_,?_⟩
  · rintro ⟨_,i',j',k',l',x',y',eq,ik,jl,ed⟩
    obtain ⟨e,f⟩ := h.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp f
    obtain rfl := sel.2.2.1 _ _ _ hik ik
    obtain rfl := sel.2.2.1 _ _ _ hjl jl
    exact ed
  · exact fun ed => ⟨hA _ _ (hC _ _ (sy.2.2.2.2.1 _ hi) (sy.2.2.2.2.1 _ hj)) (hD _ _ hx hy),
      i,j,k,l,x,y,rfl,hik,hjl,ed⟩

theorem charts_to_windows (h : Models s) (hc : Charted s) : Windowed s := by
  obtain ⟨H,b,u,E,good,can,inh,ch⟩ := hc
  exact ⟨H,b,u,E,good,can,inh,fun r B sr rb => Tower.windows h (ch r B sr rb)⟩

theorem windows_to_tangled (h : Models s) (hw : Windowed s) : Tangled s := by
  obtain ⟨H,b,u,E,good,can,inh,win⟩ := hw
  exact ⟨H,b,u,E,good,can,inh,fun r B sr rb =>
    Support.requirement h (canonicalFacts h good can).1 (win r B sr rb)⟩

theorem tangled_to_witness (h : Models s) (hs : ShiftTangled s) : LinkWitnesses s := by
  obtain ⟨H,b,u,E,f,good,can,inh,all,perm,law⟩ := hs
  have sy := (canonicalFacts h good can).1
  obtain ⟨r,sel,ri⟩ := identity_selection h sy u E
  obtain ⟨a,L,T,pr⟩ := (typed_requirement_iff h good sy).mp (all r E sel ri)
  exact ⟨H,b,u,E,f,a,L,T,good,can,inh,perm,law,pr⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def reindexSentence : Sentence Reindexing := by reify_fo
def chartSentence : Sentence Charted := by reify_fo
def windowSentence : Sentence Windowed := by reify_fo
def tangledSentence : Sentence Tangled := by reify_fo
def shiftedTangledSentence : Sentence ShiftTangled := by reify_fo
theorem reindex_closed : reindexSentence.form.Closed := by check_fo_closed
theorem chart_closed : chartSentence.form.Closed := by check_fo_closed
theorem window_closed : windowSentence.form.Closed := by check_fo_closed
theorem tangled_closed : tangledSentence.form.Closed := by check_fo_closed
theorem shifted_tangled_closed : shiftedTangledSentence.form.Closed := by check_fo_closed

def ChartModel := purify chartSentence.form
def WindowModel := purify windowSentence.form
def TTTModel := purify tangledSentence.form
def ShiftModel := purify shiftedTangledSentence.form

theorem pure_reindexing : Proves PureZFC (purify reindexSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ s h v
  apply (reindexSentence.correct s v).mpr
  intro H b u E sy
  exact ⟨identity_selection h sy u E,fun _ => reindex_exists h sy u E⟩

theorem pure_charts_to_windows : Proves PureZFC (.imp ChartModel WindowModel) := by
  apply (pure_iff (.imp chartSentence.form windowSentence.form)).mpr
  apply complete
  intro X _ s h v e
  exact (windowSentence.correct s v).mpr (charts_to_windows h ((chartSentence.correct s v).mp e))

theorem pure_windows_to_tangled : Proves PureZFC (.imp WindowModel TTTModel) := by
  apply (pure_iff (.imp windowSentence.form tangledSentence.form)).mpr
  apply complete
  intro X _ s h v e
  exact (tangledSentence.correct s v).mpr (windows_to_tangled h ((windowSentence.correct s v).mp e))

theorem pure_charts_to_tangled : Proves PureZFC (.imp ChartModel TTTModel) :=
  compose pure_charts_to_windows pure_windows_to_tangled

theorem pure_shifted_to_witnesses : Proves PureZFC (.imp ShiftModel WitnessExistence) := by
  apply (pure_iff (.imp shiftedTangledSentence.form witnessSentence.form)).mpr
  apply complete
  intro X _ s h v e
  exact (witnessSentence.correct s v).mpr
    (tangled_to_witness h ((shiftedTangledSentence.correct s v).mp e))

theorem pure_shifted_tangled_consistency : Proves PureZFC (.imp ShiftModel NFConsistency) :=
  compose pure_shifted_to_witnesses pure_witnesses_to_consistency

/-- Both inputs are substantive first-order derivations, still required. -/
theorem via_tangled (construction : Proves PureZFC ChartModel)
    (reduction : Proves PureZFC (.imp TTTModel WitnessExistence)) : Goal :=
  detach pure_witnesses_to_consistency (detach reduction
    (detach pure_charts_to_tangled construction))

end ZF.Code
