import ZF.RestoreTail

/-! Simultaneous realization of all finite selections from normalized
rank data. Even the chain length and the selection are internal. -/
namespace ZF.Restore
open Stage Tower Orbit Code
variable {M : Type} {s : Str M} {H b f n W E r G S L i j : M}

theorem previous (h : Models s) (iso : Ranks.Iso s b f) (sr : Selection s b r)
    (net : Network s W G S L) (ed : Edges s f W G S L E)
    (nn : Num s n) (ni : Num s i) (sj : Succ s i j) (ih : Ready s f n W E r G S L j) :
    Ready s f n W E r G S L i := by
  intro a k ha ik
  obtain ⟨d,t,hd,it,edge⟩ := nextEdge h iso sr ed ni sj ha ik
  have jk : Graph s f j (su s k) := (iso.1.2.2.2 _ _ _ _ ni sj ik).mpr rfl
  obtain ⟨Z,F,q,nodeZ,right⟩ := ih d _ hd jk
  obtain ⟨X,A,p,Y,B,e,nodeX,nx,ie,sq⟩ := it _ _ _ nodeZ
  refine ⟨X,A,p,nodeX,?_⟩
  intro U C g ac fx ig
  obtain ⟨u,bu,au⟩ := align h (net.2.2.1 _ _ _ _ nodeX).2.2 ig.2.1
  obtain ⟨V,D,nv⟩ := successor h G S U C
  obtain ⟨l,il⟩ := Orbit.lift h G S U C X A V D Y B g nv nx ig
  obtain ⟨m,im,folge⟩ := compIso h il.1 ie
  obtain ⟨T,v,ev,bv,av,tail⟩ := right V D m (liftAction h ac nv) (liftFixed h nv) im
  have ln : Link s W E r k U u V v := by
    intro i' j' x y w z ki kj hx hy hw hz xw yz
    obtain ⟨x',hx',wx⟩ := ig.2.1.1 _ hw
    obtain ⟨y',hy',zy⟩ := il.1.2.1.1 _ hz
    obtain ⟨z',hz',e'⟩ := ie.2.1.1 _ hy'
    have x1 := au _ _ _ hx hw hx' xw wx
    have y1 := av _ _ _ hy hz hz' yz (folge _ _ _ hz hy' hz' zy e')
    exact (edge _ _ _ _ ki kj hx hy).trans
      ((sq _ _ _ _ _ hx hy hx' hy' hz' x1 y1 e').trans
        ((il.2.2 _ _ zy).1 _ _ hw hx' wx).symm)
  obtain ⟨R,eu,tr⟩ := prepend h iso nn ni sj ik ac fx nv bu bv ln ev tail
  exact ⟨R,u,eu,bu,au,tr⟩

set_option maxHeartbeats 7000000
set_option maxRecDepth 24000

/-- Reverse induction via Separation and ordinary induction on the
propagation of a counterexample. No external induction on i is used. -/
theorem first (h : Models s) (iso : Ranks.Iso s b f) (sr : Selection s b r)
    (net : Network s W G S L) (ed : Edges s f W G S L E) (nn : Num s n) :
    Ready s f n W E r G S L s.zero := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨P,hP⟩ : ∃ P, ∀ i, s.mem i P ↔ s.mem i N ∧
      ¬ Ready s f n W E r G S L i := by separate_fo h
  have ind : Ind s P := by
    refine ⟨(hP _).mpr ⟨(hN _).mpr (numZero s),bad⟩,?_⟩
    intro i hi
    obtain ⟨m,fail⟩ := (hP _).mp hi
    have ni := (hN _).mp m
    obtain ⟨j,sj⟩ := h.adjoin i i
    exact ⟨j,(hP _).mpr ⟨(hN _).mpr (succNum h ni sj),
      fun ih => fail (previous h iso sr net ed nn ni sj ih)⟩,sj⟩
  exact ((hP _).mp (nn P ind)).2 (last h iso sr net nn)

theorem realize (h : Models s) (sy : Syntax s (store s b) H) (iso : Ranks.Iso s b f)
    (net : Network s W G S L) : ∃ E, Realizations s b f W E := by
  obtain ⟨E,ed⟩ := edges h sy iso net
  refine ⟨E,?_⟩
  intro r n sr nn
  obtain ⟨a,ha⟩ := head h iso sr (numZero s)
  have g0 : Graph s f s.zero s.zero := (iso.1.2.2.1 _).mpr rfl
  obtain ⟨X,A,p,nd,cont⟩ := first h iso sr net ed nn a _ ha g0
  obtain ⟨ac,fx,_⟩ := net.2.2.1 _ _ _ _ nd
  obtain ⟨e,ie⟩ := reflIso h G X A
  obtain ⟨D,_,_,_,_,det,tl⟩ := cont _ _ _ ac fx ie
  exact ⟨G,S,D,net.1,det,fun i _ hin => tl i _ hin (numGood h (Ray.numLt h nn hin)).2.1⟩

def Restoration (s : Str M) :=
  ∀ H b f W G S L, TreeRec.Good s H → Canonical s H b → Ranks.Iso s b f →
    Network s W G S L → ∃ E, Realizations s b f W E

def sentence : Sentence Restoration := by reify_fo
theorem closed : (purify sentence.form).Closed := by
  apply purify_closed
  check_fo_closed

theorem pure_restore : Proves PureZFC (purify sentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro T _ r h v
  apply (sentence.correct r v).mpr
  intro H b f W G S L good can iso net
  exact realize h (canonicalFacts h good can).1 iso net

end ZF.Restore
