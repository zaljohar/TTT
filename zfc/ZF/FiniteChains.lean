import ZF.Segments

/-!
# From finite coordinate realizations to the entire typed scheme

One common family E is fixed before choosing the selection and the
internal length. Consecutive links in a segment must share exactly one
coordinate graph at each intermediate rank. No action on the common
carrier is supplied. The proof below constructs that action table.
-/
namespace ZF.Code
open Stage Support
variable {M : Type} (s : Str M)

def Entry (D k X A p : M) :=
  Graph s D k (s.pair X (s.pair A p))

def Determined (D : M) :=
  ∀ k X A p Y B q, Entry s D k X A p → Entry s D k Y B q →
    X = Y ∧ A = B ∧ p = q

def Transported (D k g x y : M) :=
  ∃ X A p a d, Entry s D k X A p ∧ s.mem a X ∧ s.mem d X ∧
    Graph s p x a ∧ Graph s p y d ∧ Tower.act s A g a d

def Block (f n u E r G S D : M) :=
  Basis s G S ∧ Determined s D ∧
  ∀ i k, s.mem i n → Graph s f i k →
    ∃ X A p Y B q, Entry s D k X A p ∧ Entry s D (su s k) Y B q ∧
    Tower.Action s G S X A ∧ Tower.Fixed s G S X A ∧ Tower.Next s G S X A Y B ∧
    Tower.Bij s u X p ∧ Tower.Bij s u Y q ∧
    ∀ l m x y a d, Iter.graph s r k l → Iter.graph s r (su s k) m →
      s.mem x u → s.mem y u → s.mem a X → s.mem d Y →
      Graph s p x a → Graph s q y d → (Iter.edge s E l m x y ↔ s.mem a d)

def Realizations (b f u E : M) :=
  ∀ r n, Selection s b r → Num s n → ∃ G S D, Block s f n u E r G S D

def FiniteChains : Prop :=
  ∃ H b f u E, TreeRec.Good s H ∧ Canonical s H b ∧ Ranks.Iso s b f ∧
    (∃ x, s.mem x u) ∧ Realizations s b f u E

variable {s} {H b f u E r G S D n : M}

theorem action_table (h : Models s) (sy : Syntax s (store s b) H) (G D u : M)
    (det : Determined s D) :
    ∃ T, ∀ k X A p, (store s b).num k → Entry s D k X A p → Tower.Bij s u X p →
      Tower.Transport s G u T k X A p := by
  obtain ⟨P,hP⟩ := TreeRec.pairBox h u u
  obtain ⟨Q,hQ⟩ := TreeRec.pairBox h H P
  obtain ⟨Z,hZ⟩ := TreeRec.pairBox h G Q
  obtain ⟨T,hT⟩ : ∃ T, ∀ z, s.mem z T ↔ s.mem z Z ∧
      ∃ g k x y, z = c s g (c s k (c s x y)) ∧ Transported s D k g x y := by separate_fo h
  refine ⟨T,?_⟩
  intro k X A p nk ep bp g x y a d hg hx hy ha hd xa yd
  refine (hT _).trans ⟨?_,?_⟩
  · rintro ⟨_,g',k',x',y',e,X',A',p',a',d',et,ha',hd',xa',yd',act⟩
    obtain ⟨rfl,e'⟩ := h.pair_inj.mp e
    obtain ⟨rfl,e''⟩ := h.pair_inj.mp e'
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e''
    obtain ⟨rfl,rfl,rfl⟩ := det _ _ _ _ _ _ _ ep et
    obtain rfl := bp.2.2.1 _ _ _ hx ha ha' xa xa'
    obtain rfl := bp.2.2.1 _ _ _ hy hd hd' yd yd'
    exact act
  · exact fun act => ⟨hZ _ _ hg (hQ _ _ (sy.2.2.2.2.1 _ nk) (hP _ _ hx hy)),
      g,k,x,y,rfl,X,A,p,a,d,ep,ha,hd,xa,yd,act⟩

theorem finite_charts (h : Models s) (sy : Syntax s (store s b) H) (iso : Ranks.Iso s b f)
    (real : Realizations s b f u E) {B : M} (sr : Selection s b r)
    (ri : Reindex s b u E r B) : Tower.Charts s b u B := by
  obtain ⟨I,seg,cv⟩ := Ranks.segments h sy iso
  refine ⟨I,cv,?_⟩
  intro J hj
  obtain ⟨n,nn,init⟩ := (seg J).mp hj
  obtain ⟨G,S,D,base,det,blk⟩ := real r n sr nn
  obtain ⟨T,tr⟩ := action_table h sy G D u det
  refine ⟨G,S,T,base,?_⟩
  intro k nk hk
  obtain ⟨i,hin,ik⟩ := (init k).mp hk
  obtain ⟨X,A,p,Y,C,q,ep,eq,ax,fx,next,bp,bq,link⟩ := blk _ _ hin ik
  have sk := Shift.ns sy nk
  obtain ⟨l,_,kl⟩ := sr.2.1 _ nk
  obtain ⟨m,_,km⟩ := sr.2.1 _ sk
  refine ⟨X,A,Y,C,p,q,ax,fx,next,bp,bq,tr _ _ _ _ nk ep bp,tr _ _ _ _ sk eq bq,?_⟩
  intro x y a d hx hy ha hd xa yd
  exact (ri _ _ _ _ _ _ nk sk kl km hx hy).trans (link l m x y a d kl km hx hy ha hd xa yd)

theorem chains_to_charts (h : Models s) (fin : FiniteChains s) : Charted s := by
  obtain ⟨H,b,f,u,E,good,can,iso,inh,real⟩ := fin
  exact ⟨H,b,u,E,good,can,inh,fun _ _ => finite_charts h (canonicalFacts h good can).1 iso real⟩

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
def finiteChainSentence : Sentence FiniteChains := by reify_fo
theorem finite_chain_closed : finiteChainSentence.form.Closed := by check_fo_closed

def FiniteRealization : Form := purify finiteChainSentence.form

theorem finite_realization_sentence : PureForm FiniteRealization ∧ FiniteRealization.Closed :=
  ⟨purify_pure _,purify_closed finite_chain_closed⟩

theorem pure_chains_to_charts : Proves PureZFC (.imp FiniteRealization ChartModel) := by
  apply (pure_iff (.imp finiteChainSentence.form chartSentence.form)).mpr
  apply complete
  intro U _ r hr v e
  exact (chartSentence.correct r v).mpr (chains_to_charts hr ((finiteChainSentence.correct r v).mp e))

theorem pure_chains_to_tangled : Proves PureZFC (.imp FiniteRealization TTTModel) :=
  compose pure_chains_to_charts pure_charts_to_tangled

end ZF.Code
