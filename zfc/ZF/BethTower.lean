import ZF.BethLimit
import ZF.GraphGroup
import ZF.TowerFamily

/-!
# A single bound for the entire family of supported towers

The group, its natural action and all pointwise stabilizers fit into
the same block as the graph. An internal induction puts each stage
of any tower in that block as well. Its complete sequence and the
family of sequences are bounded in the following block.
-/
namespace ZF.Beth
open Stage
variable {M : Type} {s : Str M} {N B C D L G W E A S K X Y R f : M}

theorem Closed.autos (cl : Closed s D) (h : Models s) (ws : s.mem W D) (E : M) :
    ∃ G A, s.mem G D ∧ s.mem A D ∧ Ray.Automorphisms s W E G A := by
  obtain ⟨G,_,group,_⟩ := Ray.automorphisms h W E
  obtain ⟨V,vs,box⟩ := cl.box h ws ws
  obtain ⟨P,ps,pow⟩ := cl.power vs
  have gs : s.mem G D := by
    apply cl.sub ps
    intro g hg
    apply (pow _).mpr
    intro t ht
    obtain ⟨x,y,rfl,hx,hy,_⟩ := ((group _).mp hg).1 _ ht
    exact box x y hx hy
  obtain ⟨T,ts,tab⟩ := cl.box h gs vs
  obtain ⟨A,hA⟩ : ∃ A, ∀ t, s.mem t A ↔ s.mem t T ∧
    ∃ g x y, s.mem g G ∧ Graph s g x y ∧ t = s.pair g (s.pair x y) := by separate_fo h
  refine ⟨G,A,gs,cl.sub ts (fun _ ht => ((hA _).mp ht).1),group,?_⟩
  intro g x y
  refine (hA _).trans ⟨?_,?_⟩
  · rintro ⟨_,k,u,v,hk,hu,eq⟩
    obtain ⟨rfl,e⟩ := h.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact ⟨hk,hu⟩
  · rintro ⟨hg,xy⟩
    obtain ⟨hx,hy,_⟩ := ((group _).mp hg).entry h xy
    exact ⟨tab _ _ hg (box x y hx hy),g,x,y,hg,xy,rfl⟩

theorem Closed.stabilizers (cl : Closed s D) (gs : s.mem G D)
    (sup : Tower.Supports s G W A S) : s.mem S D := by
  obtain ⟨P,ps,pow⟩ := cl.power gs
  apply cl.sub ps
  intro J hj
  obtain ⟨_,_,stab⟩ := (sup _).mp hj
  exact (pow _).mpr (fun g hg => ((stab _).mp hg).1)

theorem Closed.towerStep (cl : Closed s D) (h : Models s) (gs : s.mem G D)
    (xs : s.mem X D) (next : Tower.Next s G S X A Y R) :
    s.mem Y D ∧ s.mem R D := by
  obtain ⟨P,ps,pow⟩ := cl.power xs
  have ys := cl.sub (Y := Y) ps (fun _ hy => (pow _).mpr (((next.1 _).mp hy).1))
  obtain ⟨V,vs,box⟩ := cl.box h ys ys
  refine ⟨ys,cl.rel h gs vs ?_⟩
  intro z hz
  obtain ⟨g,u,v,eq,hg,hu,hv,_⟩ := (next.2 _).mp hz
  exact ⟨g,_,eq,hg,box _ _ hu hv⟩

theorem Closed.towerValues (cl : Closed s D) (h : Models s)
    (gs : s.mem G D) (xs : s.mem X D) (as' : s.mem A D)
    (sf : Tower.Sequence s G S X A f) :
    ∀ i z, Num s i → Graph s f i z → s.mem z D := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨U,hu⟩ : ∃ U, ∀ n, s.mem n U ↔ s.mem n N ∧
      ∀ z, Graph s f n z → s.mem z D := by separate_fo h
  have ind : Ind s U := by
    refine ⟨(hu _).mpr ⟨(hN _).mpr (numZero s),?_⟩,?_⟩
    · intro z hz
      obtain rfl := (sf.1.2.2.1 _).mp hz
      exact cl.pair xs as'
    intro n hn
    obtain ⟨nn,ih⟩ := (hu _).mp hn
    have ni := (hN n).mp nn
    obtain ⟨m,sm⟩ := h.adjoin n n
    obtain ⟨Y,R,fy,_⟩ := sf.2.1 _ ni
    have ys := cl.fst h (ih _ fy)
    refine ⟨m,(hu _).mpr ⟨(hN _).mpr (succNum h ni sm),?_⟩,sm⟩
    intro z hz
    obtain ⟨Y',R',rfl,nx⟩ := (Tower.stepPair h).mp ((sf.1.2.2.2 _ _ _ _ ni sm fy).mp hz)
    obtain ⟨ys',rs'⟩ := cl.towerStep h gs ys nx
    exact cl.pair ys' rs'
  exact fun i z ni => ((hu _).mp (ni U ind)).2 z

/-- The same set of candidate functions bounds the sequences for all
invariant bases; no uniform finite upper bound on the stages is assumed. -/
theorem Closed.towers (cl : Closed s L) (h : Models s) (cd : Closed s D)
    (ds : s.mem D L) (ns : s.mem N L) (onat : Ray.Omega s N)
    (gs : s.mem G D) (ws : s.mem W D) (as' : s.mem A D)
    (fam : Tower.Family s G W A S K) : s.mem K L := by
  obtain ⟨P,ps,pow⟩ := cl.power (cl.trans ds ws)
  obtain ⟨V,vs,box⟩ := cl.box h ns ds
  obtain ⟨R,rs,rel⟩ := cl.power vs
  apply cl.rel h ps rs
  intro t ht
  obtain ⟨X,f,inv,eq,sf⟩ := (fam.2.2.1 _).mp ht
  have xs := cd.sub ws inv.1
  refine ⟨X,f,eq,(pow _).mpr inv.1,(rel _).mpr ?_⟩
  intro z hz
  obtain ⟨i,y,ni,rfl⟩ := sf.1.1 _ hz
  exact box _ _ ((onat _).mpr ni) (cd.towerValues h gs xs as' sf i y ni hz)

theorem tower_data (h : Models s) (four : Four s N B C D L) (ws : s.mem W D) (E : M) :
    ∃ G A S K, s.mem G D ∧ s.mem A D ∧ s.mem S D ∧ s.mem K L ∧
      Ray.Automorphisms s W E G A ∧ Tower.Family s G W A S K := by
  obtain ⟨_,cc,cd,cl⟩ := four.closures h
  have ds := four.2.2.2.2.start h
  have ns := cl.trans ds (cd.trans (four.2.2.2.1.start h)
    (cc.trans (four.2.2.1.start h) (four.2.1.start h)))
  obtain ⟨G,A,gs,as',ag⟩ := cd.autos h ws E
  obtain ⟨S,K,fam⟩ := Tower.family h (ag.permutations h)
  exact ⟨G,A,S,K,gs,as',cd.stabilizers gs fam.1,cl.towers h cd ds ns four.1 gs ws as' fam,
    ag,fam⟩

theorem tower (h : Models s) (four : Four s N B C D L) (ws : s.mem W D) (E : M) :
    ∃ G A S K, s.mem G L ∧ s.mem A L ∧ s.mem S L ∧ s.mem K L ∧
      Ray.Automorphisms s W E G A ∧ Tower.Family s G W A S K := by
  obtain ⟨G,A,S,K,gs,as',ss,ks,ag,fam⟩ := tower_data h four ws E
  have up {x} (hx : s.mem x D) := (four.closures h).2.2.2.trans (four.2.2.2.2.start h) hx
  exact ⟨G,A,S,K,up gs,up as',up ss,ks,ag,fam⟩

end ZF.Beth
