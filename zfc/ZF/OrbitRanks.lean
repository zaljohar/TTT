import ZF.OrbitMatchCount
import ZF.TowerGraph

/-!
# Matching two actual ranks over a common graph

The abstract hypotheses about permutation indices follow from composition
of automorphisms of the original graph, even at different internal ranks
and over different invariant bases. The comparison in ZF.EstimateGaps concerns
the multiplicities of stabilizers. No equality of multiplicities is assumed
in the definition of a graph or proved by the general matching theorem.
-/
namespace ZF.Orbit
open Tower Stage
variable {M : Type} (s : Str M)

def OnRank (G W A S X B : M) :=
  ∃ U F n, Invariant s G W A U ∧ Sequence s G S U A F ∧ Num s n ∧ value s F n X B

def Inherited (G W A X B : M) :=
  (∀ g, s.mem g G → Perm s X B g) ∧
  (∀ g j, s.mem g G → s.mem j G → Inverse s W A g j → Inverse s X B g j) ∧
  (∀ g j k, s.mem g G → s.mem j G → s.mem k G →
    Tower.Product s W A g j k → Tower.Product s X B g j k)

def RankComparison :=
  ∀ W R G A S X B Y C, Ray.Automorphisms s W R G A →
    OnRank s G W A S X B → OnRank s G W A S Y C →
    Synchronous s G X B Y C ∧
    ∃ D E, Classes s G X B D ∧ Classes s G Y C E ∧
      (Multiplicities s G B C D E → ∃ p, Isomorphism s G X B Y C p)

variable {s} {G W R A S X B Y C : M}

theorem inherited (h : Models s) (rank : OnRank s G W A S X B) :
    Inherited s G W A X B := by
  obtain ⟨U,F,n,iv,seq,nn,vx⟩ := rank
  obtain ⟨V,D,vd,ac,_,inv,prod⟩ := seq.2.1 n nn
  obtain ⟨z,hz⟩ := seq.1.2.1 n nn
  have eq : s.pair X B = s.pair V D := ((hz _).mp vx).trans ((hz _).mp vd).symm
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact ⟨ac.1,fun g j hg hj ij => inv _ _ hg hj (fun x y hx hy => ij _ _ (iv.1 x hx) (iv.1 y hy)),
    fun g j k hg hj hk gj => prod _ _ _ hg hj hk
      (fun x y z hx hy hz => gj _ _ _ (iv.1 x hx) (iv.1 y hy) (iv.1 z hz))⟩

theorem simultaneous (h : Models s) (ag : Ray.Automorphisms s W R G A)
    (rx : OnRank s G W A S X B) (ry : OnRank s G W A S Y C) :
    Synchronous s G X B Y C := by
  have ix := inherited h rx
  have iy := inherited h ry
  refine ⟨fun _ hg => ⟨ix.1 _ hg,iy.1 _ hg⟩,?_,?_⟩
  · intro g hg
    obtain ⟨j,hj,ij⟩ := (ag.permutations h).2.1 g hg
    exact ⟨j,hj,ix.2.1 _ _ hg hj ij,iy.2.1 _ _ hg hj ij⟩
  · intro g j hg hj
    obtain ⟨k,ak,hk⟩ := ((ag.1 _).mp hg).compose h ((ag.1 _).mp hj)
    have kg := (ag.1 k).mpr ak
    have pg : Tower.Product s W A g j k := by
      intro x y z _ _ _ xy yz
      exact (ag.2 _ _ _).mpr ⟨kg,(hk _ _).mpr ⟨y,((ag.2 _ _ _).mp xy).2,((ag.2 _ _ _).mp yz).2⟩⟩
    exact ⟨k,kg,ix.2.2 _ _ _ hg hj kg pg,iy.2.2 _ _ _ hg hj kg pg⟩

theorem identity_member (h : Models s) (ag : Ray.Automorphisms s W R G A) :
    ∃ g, s.mem g G := by
  obtain ⟨P,hp⟩ := TreeRec.pairBox h W W
  obtain ⟨g,hg⟩ : ∃ g, ∀ z, s.mem z g ↔ s.mem z P ∧
    ∃ x, s.mem x W ∧ z = s.pair x x := by separate_fo h
  have diag : ∀ x y, Graph s g x y → x = y := by
    intro x y xy
    obtain ⟨_,z,_,e⟩ := (hg _).mp xy
    obtain ⟨a,b⟩ := h.pair_inj.mp e
    exact a.trans b.symm
  have refl : ∀ x, s.mem x W → Graph s g x x :=
    fun x hx => (hg _).mpr ⟨hp _ _ hx hx,x,hx,rfl⟩
  refine ⟨g,(ag.1 g).mpr ⟨?_,fun x hx => ⟨x,refl x hx⟩,fun x hx => ⟨x,refl x hx⟩,?_⟩⟩
  · intro z hz
    obtain ⟨_,x,hx,e⟩ := (hg z).mp hz
    exact ⟨x,x,e,hx,hx,fun _ => Iff.rfl⟩
  · intro x y u v xy uv
    obtain rfl := diag _ _ xy
    obtain rfl := diag _ _ uv
    exact ⟨Iff.rfl,Iff.rfl⟩

theorem compareRanks (h : Models s) : RankComparison s := by
  intro W R G A S X B Y C ag rx ry
  obtain ⟨D,dx⟩ := classes h G X B
  obtain ⟨E,dy⟩ := classes h G Y C
  have sy := simultaneous h ag rx ry
  exact ⟨sy,D,E,dx,dy,from_multiplicities h sy (identity_member h ag) dx dy⟩

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def rankSentence : Sentence RankComparison := by reify_fo
theorem rank_closed : rankSentence.form.Closed := by check_fo_closed
theorem pure_rank_matching : Proves PureZFC (purify rankSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ r h v
  exact (rankSentence.correct r v).mpr (compareRanks h)
end ZF.Orbit
