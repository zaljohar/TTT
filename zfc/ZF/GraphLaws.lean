import ZF.GraphVertex
import ZF.TowerGraph

/-!
# A single graph, its supported powers, and the matching obstruction

The family of towers occurs in the same first-order statement as the
extension laws. In every supported second power over a profile tail,
the induced partner relation fails to pair all elements uniquely.
-/
namespace ZF.Ray
open Stage
variable {M : Type} (s : Str M)

def Partner (t x y : M) := x ≠ y ∧ ∃ U, s.mem U t ∧ s.mem x U ∧ s.mem y U

def Pairs (X t : M) := ∀ x, s.mem x X → ∃ y, s.mem y X ∧ Partner s t x y ∧
  ∀ z, s.mem z X → Partner s t x z → z = y

def NoPairs (N W G A S : M) := ∀ P X Y B Z D, Tower.Profile s N P →
  Tower.Region s W P X → Tower.Next s G S X A Y B → Tower.Next s G S Y B Z D →
  ∀ t, s.mem t Z → ¬ Pairs s X t

variable {s} {N L C F J W E G A S P X Y B Z D t x y g z : M}

theorem partnerMove (h : Models s) (ac : Tower.Action s G S X A)
    (nx : Tower.Next s G S X A Y B)
    (sub : Tower.Sub s t Y) (hg : s.mem g G) (st : Tower.Carries s Y B g t t)
    (hx : s.mem x X) (hy : s.mem y X) (hz : s.mem z X)
    (gx : Tower.act s A g x x) (gy : Tower.act s A g y z) (hp : Partner s t x y) :
    Partner s t x z := by
  obtain ⟨ne,U,hu,hxu,hyu⟩ := hp
  have hU := sub _ hu
  obtain ⟨V,hV,uv⟩ := (Tower.liftPerm h ac nx hg).1 U hU
  have mv := (Tower.transfer h nx.2 hg hU hV).mp uv
  refine ⟨?_,V,(st U V hU hV uv).mp hu,(mv x x hx hx gx).mp hxu,(mv y z hy hz gy).mp hyu⟩
  intro eq
  subst z
  exact ne ((ac.1 _ hg).2.2.2 _ _ _ hx hy hx gx gy)

theorem regionFresh (h : Models s) (b : Built s N L C F J W E)
    (prof : Tower.Profile s N P) (reg : Tower.Region s W P X)
    {U : M} (hu : Tower.Fin s W U) : ∃ x, s.mem x X ∧ ¬ s.mem x U := by
  obtain ⟨k,hk,zk⟩ := prof.2.1 _ ((b.omega _).mpr (numZero s))
  have hc := b.base (numZero s) ((b.omega _).mp hk)
  obtain ⟨x,hx,ca,hout,_⟩ := freshPoint h b U s.zero _ hu hc
  exact ⟨x,(reg _).mpr ⟨hx,s.zero,k,k,⟨_,ca,.inl rfl⟩,zk,.inl rfl⟩,hout⟩

theorem noPairs (h : Models s) (b : Built s N L C F J W E)
    (ag : Automorphisms s W E G A) (ss : Tower.Supports s G W A S) :
    NoPairs s N W G A S := by
  intro P X Y B Z D prof reg nx ny t ht hp
  have iv := Tower.regionInv h ag reg
  have ac := Tower.restrict iv (Tower.action h ss (ag.permutations h))
  obtain ⟨sub,R,hr,st⟩ := (ny.1 _).mp ht
  obtain ⟨U,hu,stab⟩ := (ss _).mp hr
  have belongs (x y : M) (hx : s.mem x X) (hy : s.mem y X) (xy : Partner s t x y) :
      s.mem y U := by
    obtain ⟨V,hv⟩ := h.adjoin U x
    have fm := Tower.finIns hu (iv.1 x hx) hv
    have hmem : s.mem y V := by
      apply rigid h b ag V y fm (iv.1 _ hy)
      intro g hg fix
      have gu : s.mem g R := (stab g).mpr ⟨hg,fun z hz =>
        (ag.2 _ _ _).mpr ⟨hg,fix z ((hv z).mpr (.inl hz))⟩⟩
      have gx := (ag.2 g x x).mpr ⟨hg,fix x ((hv x).mpr (.inr rfl))⟩
      obtain ⟨z,hz,gy⟩ := (ac.1 _ hg).1 _ hy
      have xz := partnerMove h ac nx sub hg (st _ hg gu) hx hy hz gx gy xy
      obtain ⟨w,_,_,un⟩ := hp x hx
      have eq : z = y := (un z hz xz).trans (un y hy xy).symm
      subst z
      exact ((ag.2 _ _ _).mp gy).2
    exact ((hv y).mp hmem).resolve_right xy.1.symm
  obtain ⟨x,hx,hout⟩ := regionFresh h b prof reg hu
  obtain ⟨y,hy,ne,hh⟩ := hp x hx
  obtain ⟨ne,U',hut,hxu,hyu⟩ := ne
  exact hout (belongs y x hy hx ⟨ne.symm,U',hut,hyu,hxu⟩)

def GraphLaws (s : Str M) : Prop :=
  ∃ N L C F J W E g G A S K,
    Built s N L C F J W E ∧ Homogeneous s C F W E ∧ ColourAutos s C F W E ∧
    FullClasses s N C W ∧ UpIso s W E g ∧ Automorphisms s W E G A ∧
    Tower.Permutations s G W A ∧ Tower.Family s G W A S K ∧ Tower.Profiles s N W G A S K ∧
    Incidence s C W E ∧ FinExtend s W E G ∧ Rigid s W G ∧ NoPairs s N W G A S

theorem laws (h : Models s) : GraphLaws s := by
  obtain ⟨N,L,C,F,J,W,E,g,G,A,S,K,b,ho,au,fc,up,ag,ac,fam,prof⟩ := Tower.graphTowers h
  exact ⟨N,L,C,F,J,W,E,g,G,A,S,K,b,ho,au,fc,up,ag,ac,fam,prof,
    freshPoint h b,finiteExtension h b ag,rigid h b ag,noPairs h b ag fam.1⟩

set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
def lawSentence : Sentence GraphLaws := by reify_fo
theorem law_closed : lawSentence.form.Closed := by check_fo_closed
theorem pure_law_closed : (purify lawSentence.form).Closed := purify_closed law_closed

theorem pure_graph_laws : Proves PureZFC (purify lawSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ r hr v
  exact (lawSentence.correct _ _).mpr (laws hr)

end ZF.Ray
