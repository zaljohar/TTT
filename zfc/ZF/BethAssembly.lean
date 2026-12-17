import ZF.Assembly
import ZF.BethGraph
import ZF.BethChain
import ZF.BethCommon
import ZF.BethTower
import ZF.BethStream

/-!
# One bound for the construction

The fourth block contains the graph data, all its supported towers, a
single coordinate table shared by the profiles, and the assembled links.
The conclusion quantifies over the internal selections and lengths.
-/
namespace ZF.Beth
open Code Stage
variable {M : Type} (s : Str M)

def SmallAssembly (L N H b f W E : M) :=
  s.mem N L ∧ s.mem H L ∧ s.mem b L ∧ s.mem f L ∧ s.mem W L ∧ s.mem E L ∧
  TreeRec.Good s H ∧ Canonical s H b ∧ Ranks.Iso s b f ∧ Ultra.Inh s W ∧
  Realizations s b f W E ∧ EveryChain s H b W E ∧
  ∃ R P F J T g G A S K U,
    s.mem R L ∧ s.mem P L ∧ s.mem F L ∧ s.mem J L ∧ s.mem T L ∧ s.mem g L ∧
    s.mem G L ∧ s.mem A L ∧ s.mem S L ∧ s.mem K L ∧ s.mem U L ∧
    Ray.Built s N R P F J W T ∧ Ray.UpIso s W T g ∧ Ray.Automorphisms s W T G A ∧
    Tower.Family s G W A S K ∧ Tower.Profiles s N W G A S K ∧
    Tower.CommonRanks s N W G A S K U ∧ Restore.Bounds s N W K ∧ Restore.Gaps s N W G K

def HasSmallAssembly :=
  ∃ N B C D L H b f W E, Four s N B C D L ∧ SmallAssembly s L N H b f W E

variable {s}

theorem smallAssembly (h : Models s) : HasSmallAssembly s := by
  obtain ⟨H,b,good,can,sy,ni,_⟩ := canonicalCodes h
  obtain ⟨f,iso⟩ := Ranks.iso h sy ni
  obtain ⟨N,R,P,F,J,W,T,g,bl,_,_,fc,up⟩ := Ray.upward h
  obtain ⟨B,C,D,L,four⟩ := four h bl.omega
  obtain ⟨_,cc,cd,cl⟩ := four.closures h
  obtain ⟨nb,pc,wd,rd,fd,jd,td⟩ := graph_data h four bl
  have dl := four.2.2.2.2.start h
  have dc := four.2.2.2.1.start h
  have fromC {x} (u : s.mem x C) := cl.trans dl (cd.trans dc u)
  have ns := fromC (cc.trans (four.2.2.1.start h) nb)
  have hs := fromC (tree_small h four good)
  have ws := cl.trans dl wd
  have bs := cl.sub hs (Y := b) (fun z hz => ((can z).mp hz).1)
  have fs := rankBound h cl ns hs bl.omega good can iso
  obtain ⟨G,A,S,K,gs,as',ss,ks,ag,fam⟩ := tower h four wd T
  have prof := Tower.profiles h bl fc ag fam
  obtain ⟨U,us,common⟩ := commonRanks h cl ws ks prof
  obtain ⟨bd,gap⟩ := Estimate.both h bl ag fam
  obtain ⟨E₀,all⟩ := Restore.assembleFromBounds h good can iso bl up ag fam prof common bd gap
  obtain ⟨E,es,real,chains⟩ := trimChain h cl hs ws good can iso all
  obtain ⟨p,hp⟩ := (fc _ (bl.base (numZero s) (numZero s))).2
  obtain ⟨x,gx⟩ := hp.2.1 _ ((bl.omega _).mpr (numZero s))
  obtain ⟨_,y,_,_,hy,_⟩ := hp.1 _ gx
  exact ⟨N,B,C,D,L,H,b,f,W,E,four,ns,hs,bs,fs,ws,es,good,can,iso,⟨y,hy⟩,real,chains,
    R,P,F,J,T,g,G,A,S,K,U,cl.trans dl rd,fromC pc,cl.trans dl fd,cl.trans dl jd,
    cl.trans dl td,cl.rel h ws ws up.1,gs,as',ss,ks,us,bl,up,ag,fam,prof,common,bd,gap⟩

end ZF.Beth
