import ZF.BethStreamBase
import ZF.Los

/-!
All stream and quotient witnesses can be chosen in one powerset block.
The only size assumptions are on the natural numbers, the set of syntax
codes and the original common carrier. No size hypothesis on the original
typed relation is used.
-/
namespace ZF.Beth
open TreeRec Stage Code Product Cyl
variable {M : Type} (s : Str M)

def InBlock (L I G U S D T V F Q p B r : M) :=
  s.mem I L ∧ s.mem G L ∧ s.mem U L ∧ s.mem S L ∧ s.mem D L ∧ s.mem T L ∧
    s.mem V L ∧ s.mem F L ∧ s.mem Q L ∧ s.mem p L ∧ s.mem B L ∧ s.mem r L

def StreamData (N H b W I G U S D T V F Q p B r : M) :=
  Stream.Index s N I ∧ Stream.Basic s N I G ∧ System s N I G U S D T ∧
    Factors s H b I G W V ∧ Tails s b I W V S ∧ LocalSpace s I G W F ∧
    LocalChoice s I G W F ∧ Atomic s I U F Q p ∧ Read s b U V p B ∧
    Ultra.Inh s Q ∧ Iter.Permutation s Q r ∧ Iter.ShiftLaw s b Q B r ∧
    TypedRequirement s H b Q B

variable {s} {L N I G U S D T V F Q p W H b B E Z : M}

theorem Closed.factors (cl : Closed s L) (h : Models s)
    (hs : s.mem H L) (ws : s.mem W L) (is' : s.mem I L)
    (onat : Ray.Omega s N) (sy : Syntax s (store s b) H) (iz : Ranks.Iso s b Z)
    (fd : FactorDomain s N Z I T W E V) : s.mem V L := by
  obtain ⟨A,as',aa⟩ := cl.box h hs hs
  obtain ⟨C,cs,cc⟩ := cl.box h ws ws
  obtain ⟨D,ds,dd⟩ := cl.box h as' cs
  obtain ⟨P,ps,pow⟩ := cl.power ds
  apply cl.rel h is' ps
  intro z hz
  obtain ⟨i,hi,t,B,eq,_,tab⟩ := fd z hz
  refine ⟨i,B,eq,hi,(pow _).mpr ?_⟩
  intro y hy
  obtain ⟨k,l,x,d,_,_,rfl,hx,hd,⟨i,_,ni,_,ik,_⟩,⟨j,_,nj,_,jl,_⟩,_⟩ := (tab _).mp hy
  exact dd _ _ (aa k l (sy.2.2.2.2.1 _ (iz.2.1 _ _ ((onat _).mp ni) ik))
    (sy.2.2.2.2.1 _ (iz.2.1 _ _ ((onat _).mp nj) jl))) (cc x d hx hd)

theorem streamBound (h : Models s) (cl : Closed s L) {N H b W E : M}
    (ns : s.mem N L) (hs : s.mem H L) (ws : s.mem W L)
    (onat : Ray.Omega s N) (good : TreeRec.Good s H) (hb : Canonical s H b)
    (ne : Ultra.Inh s W) (all : EveryChain s H b W E) :
    ∃ I G U S D T V F Q p B r, InBlock s L I G U S D T V F Q p B r ∧
      StreamData s N H b W I G U S D T V F Q p B r := by
  obtain ⟨sy,ni,_⟩ := canonicalFacts h good hb
  obtain ⟨Z,iz⟩ := Ranks.iso h sy ni
  obtain ⟨I,G,U,S,D,T,idx,bg,ft,sys⟩ := Stream.indexedSystem h onat
  have is' := cl.index h ns idx
  have gs := cl.basis h is' bg
  have us := cl.filter is' sys.2.1
  have ss := cl.fn h is' is' sys.2.2.1.1
  have ds := cl.fn h is' is' sys.2.2.2.1.1
  have ts := cl.future h is' ft
  obtain ⟨V,fd,fv,tail⟩ := factors_exact h onat iz sy sys all
  have vs := cl.factors h hs ws is' onat sy iz fd
  obtain ⟨F,sp⟩ := local_space h I G W
  have fs := cl.representatives h is' ws sp
  have lc := local_choice h ne sp
  have fam : Family s I F := fun _ hf => ((sp _).mp hf).1.1
  obtain ⟨Q,p,atq⟩ := atomic_transfer h I U F sys.2.1 fam
  have qs := cl.quotient fs atq.1
  have ps := cl.projection h fs qs atq.2.1
  obtain ⟨B₀,rd₀⟩ := quotient_links h sy sys.2.1.1 fam atq V
  obtain ⟨B,bs,rd⟩ := cl.read h hs qs sy atq.2.1 rd₀
  obtain ⟨r₀,pr₀,law₀⟩ := permutation h sy sys fv tail sp atq rd
  obtain ⟨r,rs,pr,law⟩ := cl.shift h qs pr₀ law₀
  have req := transferLaw h H b I G U W V F Q p B good hb sys.1 sys.2.1 ne fv sp lc atq rd
  obtain ⟨f,hf⟩ := local_inh h sys.1 lc
  obtain ⟨x,fx,_⟩ := atq.2.2.1 f hf
  have live : Ultra.Inh s Q := ⟨x,((atq.2.1.atPair h _ _).mp fx).1⟩
  exact ⟨I,G,U,S,D,T,V,F,Q,p,B,r,⟨is',gs,us,ss,ds,ts,vs,fs,qs,ps,bs,rs⟩,
    idx,bg,sys,fv,tail,sp,lc,atq,rd,live,pr,law,req⟩

theorem streamLinks (h : Models s) (cl : Closed s L) {N H b W E : M}
    (ns : s.mem N L) (hs : s.mem H L) (ws : s.mem W L)
    (onat : Ray.Omega s N) (good : TreeRec.Good s H) (hb : Canonical s H b)
    (ne : Ultra.Inh s W) (all : EveryChain s H b W E) :
    ∃ Q B r, s.mem Q L ∧ s.mem B L ∧ s.mem r L ∧ Ultra.Inh s Q ∧
      Iter.Permutation s Q r ∧ Iter.ShiftLaw s b Q B r ∧ TypedRequirement s H b Q B := by
  obtain ⟨_,_,_,_,_,_,_,_,Q,_,B,r,small,data⟩ := streamBound h cl ns hs ws onat good hb ne all
  obtain ⟨_,_,_,_,_,_,_,_,qs,_,bs,rs⟩ := small
  obtain ⟨_,_,_,_,_,_,_,_,_,rest⟩ := data
  exact ⟨Q,B,r,qs,bs,rs,rest⟩

theorem streamModel (h : Models s) (cl : Closed s L) {N H b W E : M}
    (ns : s.mem N L) (hs : s.mem H L) (ws : s.mem W L)
    (onat : Ray.Omega s N) (good : TreeRec.Good s H) (hb : Canonical s H b)
    (ne : Ultra.Inh s W) (all : EveryChain s H b W E) :
    ∃ Q, s.mem Q L ∧ BoundedModel s L H b Q := by
  obtain ⟨Q,B,r,qs,_,_,inh,perm,law,req⟩ := streamLinks h cl ns hs ws onat good hb ne all
  exact ⟨Q,qs,smallModel h cl hs qs good hb inh perm law req⟩

end ZF.Beth
