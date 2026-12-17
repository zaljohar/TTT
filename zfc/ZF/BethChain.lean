import ZF.BethBase
import ZF.FiniteChains

/-! Restrict the links to the actual code and carrier domains. Every
internal selection reads the same entries, so the original witnesses for
all finite segments are still valid. -/
namespace ZF.Beth
open Code Stage
variable {M : Type} {s : Str M} {N H b L W f E E' r n G S D : M}

theorem rankBound (h : Models s) (cl : Closed s L) (ns : s.mem N L)
    (hs : s.mem H L) (onat : Ray.Omega s N) (good : TreeRec.Good s H)
    (can : Canonical s H b) (iso : Ranks.Iso s b f) : s.mem f L := by
  have sy := (canonicalFacts h good can).1
  apply cl.rel h ns hs
  intro t ht
  obtain ⟨i,k,ni,rfl⟩ := iso.1.1 _ ht
  exact ⟨i,k,rfl,(onat _).mpr ni,sy.2.2.2.2.1 _ (iso.2.1 _ _ ni ht)⟩

def Trimmed (s : Str M) (H W E E' : M) :=
  ∀ z, s.mem z E' ↔ s.mem z E ∧ ∃ i j x y, z = s.pair (s.pair i j) (s.pair x y) ∧
    s.mem i H ∧ s.mem j H ∧ s.mem x W ∧ s.mem y W

theorem trimLinks (h : Models s) (cl : Closed s L) (hs : s.mem H L)
    (ws : s.mem W L) (E : M) : ∃ E', s.mem E' L ∧ Trimmed s H W E E' := by
  obtain ⟨C,cs,cc⟩ := cl.box h hs hs
  obtain ⟨A,as',aa⟩ := cl.box h ws ws
  obtain ⟨V,vs,vv⟩ := cl.box h cs as'
  obtain ⟨R,hr⟩ : ∃ R, ∀ z, s.mem z R ↔ s.mem z V ∧ s.mem z E ∧
      ∃ i j x y, z = s.pair (s.pair i j) (s.pair x y) ∧
        s.mem i H ∧ s.mem j H ∧ s.mem x W ∧ s.mem y W := by separate_fo h
  refine ⟨R,cl.sub vs (fun _ hz => ((hr _).mp hz).1),
    fun z => (hr _).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨_,i,j,x,y,rfl,hi,hj,hx,hy⟩ := e
  exact vv _ _ (cc _ _ hi hj) (aa _ _ hx hy)

theorem Trimmed.edge (te : Trimmed s H W E E') {i j x y : M}
    (hi : s.mem i H) (hj : s.mem j H) (hx : s.mem x W) (hy : s.mem y W) :
    Iter.edge s E' i j x y ↔ Iter.edge s E i j x y :=
  (te _).trans ⟨And.left,fun e => ⟨e,i,j,x,y,rfl,hi,hj,hx,hy⟩⟩

theorem selection_target (h : Models s) (sy : Syntax s (store s b) H)
    (sr : Selection s b r) {i j : M} (ij : Iter.graph s r i j) : s.mem j H := by
  obtain ⟨x,y,_,ny,eq⟩ := sr.1 _ ij
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact sy.2.2.2.2.1 _ ny

theorem Trimmed.segment (te : Trimmed s H W E E') (h : Models s)
    (sy : Syntax s (store s b) H) (sr : Selection s b r)
    (blk : Code.Block s f n W E r G S D) : Code.Block s f n W E' r G S D := by
  refine ⟨blk.1,blk.2.1,?_⟩
  intro i k hi ik
  obtain ⟨X,A,p,Y,B,q,ep,eq,ac,fx,nx,bp,bq,link⟩ := blk.2.2 _ _ hi ik
  refine ⟨X,A,p,Y,B,q,ep,eq,ac,fx,nx,bp,bq,?_⟩
  intro l m x y a d kl km hx hy ha hd xa yd
  exact (te.edge (selection_target h sy sr kl) (selection_target h sy sr km) hx hy).trans
    (link _ _ _ _ _ _ kl km hx hy ha hd xa yd)

theorem Trimmed.realizations (te : Trimmed s H W E E') (h : Models s)
    (sy : Syntax s (store s b) H) (real : Realizations s b f W E) :
    Realizations s b f W E' := by
  intro r n sr nn
  obtain ⟨G,S,D,bl⟩ := real _ _ sr nn
  exact ⟨G,S,D,te.segment h sy sr bl⟩

theorem Trimmed.chain_iff (te : Trimmed s H W E E') (h : Models s)
    (sy : Syntax s (store s b) H) : EveryChain s H b W E ↔ EveryChain s H b W E' := by
  have e {r B} (sr : Selection s b r) : Reindex s b W E r B ↔ Reindex s b W E' r B := by
    constructor
    · intro ri i j k l x y ni nj ik jl hx hy
      exact (ri _ _ _ _ _ _ ni nj ik jl hx hy).trans
        (te.edge (selection_target h sy sr ik) (selection_target h sy sr jl) hx hy).symm
    · intro ri i j k l x y ni nj ik jl hx hy
      exact (ri _ _ _ _ _ _ ni nj ik jl hx hy).trans
        (te.edge (selection_target h sy sr ik) (selection_target h sy sr jl) hx hy)
  exact ⟨fun a _ _ sr ri => a _ _ sr ((e sr).mpr ri),
    fun a _ _ sr ri => a _ _ sr ((e sr).mp ri)⟩

theorem trimChain (h : Models s) (cl : Closed s L)
    (hs : s.mem H L) (ws : s.mem W L) (good : TreeRec.Good s H)
    (can : Canonical s H b) (iso : Ranks.Iso s b f) (real : Realizations s b f W E) :
    ∃ E', s.mem E' L ∧ Realizations s b f W E' ∧ EveryChain s H b W E' := by
  have sy := (canonicalFacts h good can).1
  obtain ⟨R,rs,trim⟩ := trimLinks h cl hs ws E
  refine ⟨R,rs,trim.realizations h sy real,(trim.chain_iff h sy).mp ?_⟩
  intro r B sr ri
  exact Support.requirement h sy (Tower.windows h (finite_charts h sy iso real sr ri))

end ZF.Beth
