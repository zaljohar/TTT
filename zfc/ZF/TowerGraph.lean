import ZF.TowerLower
import ZF.GraphGroup

/-!
# A single supported tower family for the constructed ray graph

All invariant carriers use the same automorphism group and the same
set of pointwise stabilizers of finite vertex sets. In particular the
family simultaneously handles the tails selected by every internal
natural-valued profile on the rays. Every rank of every such profile
admits an injection of the entire vertex set.
-/
namespace ZF.Tower
open Stage Ray
variable {M : Type} (s : Str M)

def Profile (N P : M) : Prop :=
  (∀ z, s.mem z P → ∃ i k, z = s.pair i k ∧ s.mem i N ∧ s.mem k N) ∧
  (∀ i, s.mem i N → ∃ k, s.mem k N ∧ Graph s P i k) ∧
  (∀ i k j, Graph s P i k → Graph s P i j → k = j)

def Region (W P X : M) : Prop :=
  ∀ x, s.mem x X ↔ s.mem x W ∧
    ∃ i k m, Position s x i k ∧ Graph s P i m ∧ (m = k ∨ s.mem m k)

def Profiles (N W G A S K : M) : Prop :=
  ∀ P, Profile s N P → ∃ X f, Region s W P X ∧ Graph s K X f ∧
    Sequence s G S X A f ∧
    ∀ n, Num s n → ∀ Y B, value s f n Y B → Embeds s W Y

def GraphTowers : Prop :=
  ∃ N B C F D W E g G A S K,
    Built s N B C F D W E ∧ Homogeneous s C F W E ∧ ColourAutos s C F W E ∧
    FullClasses s N C W ∧ UpIso s W E g ∧ Automorphisms s W E G A ∧
    Permutations s G W A ∧ Family s G W A S K ∧ Profiles s N W G A S K

variable {s} {N B C F D W E G A S K X P : M}

theorem region (h : Models s) (W P : M) : ∃ X, Region s W P X := by
  unfold Region
  separate_fo h

theorem regionInv (h : Models s) (ag : Automorphisms s W E G A)
    (reg : Region s W P X) : Invariant s G W A X := by
  refine ⟨fun _ hx => ((reg _).mp hx).1,?_⟩
  intro g x y hg hx hy axy
  obtain ⟨_,i,k,m,⟨a,ca,ha⟩,im,le⟩ := (reg x).mp hx
  have xy := ((ag.2 _ _ _).mp axy).2
  have same := (((ag.1 _).mp hg).entry h xy).2.2 a
  exact (reg y).mpr ⟨hy,i,k,m,⟨a,same.mp ca,ha⟩,im,le⟩

theorem regionBig (h : Models s) (b : Built s N B C F D W E)
    (fc : FullClasses s N C W) (prof : Profile s N P) (reg : Region s W P X) :
    Embeds s W X := by
  obtain ⟨k,hk,zk⟩ := prof.2.1 _ ((b.omega _).mpr (numZero s))
  have hc := b.base (numZero s) ((b.omega _).mp hk)
  obtain ⟨f,hf⟩ := (fc _ hc).1
  refine ⟨f,?_,fun _ _ _ _ _ _ _ _ => hf.2.2 _ _ _ _⟩
  intro x hx
  obtain ⟨y,xy⟩ := hf.2.1 _ hx
  obtain ⟨w,z,e,_,hz,ca⟩ := hf.1 _ xy
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  exact ⟨y,(reg _).mpr ⟨hz,s.zero,k,k,⟨_,ca,.inl rfl⟩,zk,.inl rfl⟩,xy⟩

theorem profiles (h : Models s) (b : Built s N B C F D W E)
    (fc : FullClasses s N C W) (ag : Automorphisms s W E G A)
    (fam : Family s G W A S K) : Profiles s N W G A S K := by
  intro P prof
  obtain ⟨X,reg⟩ := region h W P
  obtain ⟨fx,f,hf,sf⟩ := fam.2.2.2 X (regionInv h ag reg)
  exact ⟨X,f,reg,(hf f).mpr rfl,sf,lower h sf fx (regionBig h b fc prof reg)⟩

theorem graphTowers (h : Models s) : GraphTowers s := by
  obtain ⟨N,B,C,F,D,W,E,g,b,ho,au,fc,up⟩ := upward h
  obtain ⟨G,A,ag,ac⟩ := group h W E
  obtain ⟨S,K,fam⟩ := family h ac
  exact ⟨N,B,C,F,D,W,E,g,G,A,S,K,b,ho,au,fc,up,ag,ac,fam,profiles h b fc ag fam⟩

set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
def graphTowerSentence : Sentence GraphTowers := by reify_fo
theorem graph_tower_closed : graphTowerSentence.form.Closed := by check_fo_closed
theorem pure_graph_tower_closed : (purify graphTowerSentence.form).Closed :=
  purify_closed graph_tower_closed

theorem pure_graph_towers : Proves PureZFC (purify graphTowerSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro U _ r hr v
  exact (graphTowerSentence.correct _ _).mpr (graphTowers hr)

end ZF.Tower
