import ZF.RestoreNodes

/-!
# The square at the first restored gap

D is obtained by cutting (a,b) out of the full list. Each possible
suffix starts on a list J full through b. Cutting the same interval
from J gives I. The edge is chosen using only D and the full list,
before J is supplied. Its realization uses all four lists.
-/
namespace ZF.Restore
open Stage Tower Orbit

variable {M : Type} {s : Str M}
  {N W R K G S U A T a b L O D E V M₀ H : M}

/-- Reverse the normalization at a known image. -/
lemma recover {X Y p q r x z y : M} (bp : Bij s W Y p) (bq : Bij s X Y q)
    (br : Bij s W X r) (al : Align s W X Y p q r) (hx : s.mem x W)
    (hz : s.mem z X) (hy : s.mem y Y) (xy : Graph s p x y) (zy : Graph s q z y) :
    Graph s r x z := by
  obtain ⟨u,hu,xu⟩ := br.1 _ hx
  obtain ⟨v,hv,uv⟩ := bq.1 _ hu
  obtain rfl := bp.2.2.1 _ _ _ hx hy hv xy (al _ _ _ hx hu hv xu uv)
  obtain rfl := bq.2.2.2 _ _ _ hz hu hy zy uv
  exact xu

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

namespace Context

theorem interval (c : Context s N W R G A S K U) (bl : Ray.Built s N L O D E W R)
    (st : Sheet s W K N M₀ T) (sh : Shifts s N W R K V)
    (nds : Nodes s N W G K U V T H) (ok : Usable s a b) :
    ∃ t, Interval s W G S H a b t := by
  have h := c.h
  have na := ok.1
  have nb := ok.2.1
  obtain ⟨m,sm⟩ := h.adjoin a a
  have nm := succNum h na sm
  have fna := full h c.om na
  have fnb := full h c.om nb
  obtain ⟨D₀,cd⟩ := cut h N a b
  have fd := cutFull h fnb ok cd
  obtain ⟨D₁,Td,sd⟩ := c.sheet D₀
  have sd' := c.fromSheet sd
  have st' := c.fromSheet st
  obtain ⟨d,md⟩ := sh.1 _ _ _ _ _ _ na fd sd st
  obtain ⟨Jd,td⟩ := c.trace bl sd st na (sh.2.1 _ _ _ _ _ _ _ na fd sd st md)
  obtain ⟨Xa,Aa,Ma,Ba,πd,_,vXa,vMa,gπd,bπd,_⟩ := td.2 _ na (.inl rfl)
  obtain ⟨Ya,Ca,vYa,_,_⟩ := sd'.2.1 _ nm
  obtain ⟨Mb,Bb,vMb,aMb,_⟩ := st'.2.1 _ nb
  have vD := viewCut h sd fnb cd ok sm vYa
  have vb := viewFull h st fnb nb vMb
  obtain ⟨ca,bca,uca⟩ := c.selected na (viewFull h st fna na vMa)
  obtain ⟨cb,bcb,ucb⟩ := c.selected nb vb
  obtain ⟨α,iα⟩ := c.matchGap ok cd vD vb
  obtain ⟨pd,bpd,apd⟩ := align h bca.1 bπd
  obtain ⟨qd,bqd,aqd⟩ := align h bcb.1 iα.2.1
  obtain ⟨t,rt⟩ := relation h bpd bqd
  refine ⟨t,?_⟩
  intro Z C q nd
  obtain ⟨_,bq,J,J₀,Tj,Mb',Bb',cb',w,Jw,Q,fj,sj,vZ,vMb',gcb,mw,tw,gQ,aq⟩ :=
    (nds _ _ _ _).mp nd
  obtain ⟨rfl,rfl⟩ := eqValue h st' nb vMb vMb'
  obtain rfl := (ucb _).mp gcb
  obtain ⟨I,ci⟩ := cut h J a b
  have fi := cutFull h fj ok ci
  obtain ⟨I₀,Ti,si⟩ := c.sheet I
  obtain ⟨tow,w',mw',vert⟩ := sh.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok sm fj cd ci si sd st md mw
  obtain ⟨Jp,tp⟩ := c.trace bl si sd nm tow
  obtain ⟨Jr,tr⟩ := c.trace bl si st na (sh.2.1 _ _ _ _ _ _ _ na fi si st mw')
  have si' := c.fromSheet si
  have sj' := c.fromSheet sj
  obtain ⟨X,B,Ma',Ba',r,_,vX,vMa',gr,br,_⟩ := tr.2 _ na (.inl rfl)
  obtain ⟨rfl,rfl⟩ := eqValue h st' na vMa vMa'
  obtain ⟨p,bp,ap⟩ := cleanAlign h bca.1 br
  have node : Node s H a X B p := (nds _ _ _ _).mpr
    ⟨na,bp,I,I₀,Ti,Ma,Ba,ca,w',Jr,r,fi,si,vX,vMa,(uca _).mpr rfl,mw',tr,gr,ap⟩
  obtain ⟨Y,F,Ya',Ca',P,Ball,vY,vYa',gP,bP,localP,travelP⟩ := tp.2 _ nm (.inl rfl)
  obtain ⟨rfl,rfl⟩ := eqValue h sd' nm vYa vYa'
  obtain ⟨bQ,_,localQ,travelQ⟩ := atTrace h sj' st' tw nb (.inl rfl) vZ vMb gQ
  have shared := Ray.shared h bl c.ag tow.1 localP localQ travelP travelQ
  have aY := (c.facts nb (viewCut h si fj ci ok sm vY)).1
  have aZ := (c.facts nb (viewFull h sj fj nb vZ)).1
  obtain ⟨γ,iγ,cm⟩ := conjugate h aY aZ aMb bP bQ iα shared
  have nx := succession h si'.1 na sm vX vY
  refine ⟨X,B,p,Y,F,γ,node,nx,iγ,?_⟩
  obtain ⟨π,hπ⟩ := tp.1.2.1 a na
  have gπ := (hπ _).mpr rfl
  have bπ := (atTrace h si' sd' tp na (.inr (succMem sm)) vX vXa gπ).1
  have mul := composeThrough h si' sd' st' tp td tr na sm vert
    _ _ _ _ _ _ _ _ _ vX vXa vMa gπ gπd gr
  have link := linkImages h si' sd' tp na sm vX vXa vY vYa gπ gP
  intro x y u v z hx hy hu hv hz xu yz vz
  obtain ⟨u',hu',uu⟩ := bπ.1 _ hu
  obtain ⟨v',hv',vv⟩ := bP.1 _ hv
  obtain ⟨u₀,hu₀,du⟩ := bπd.1 _ hu'
  obtain ⟨z₀,hz₀,qz⟩ := bQ.1 _ hz
  have caX := ap _ _ _ hx hu hu₀ xu (mul _ _ _ hu hu' hu₀ uu du)
  have cbY := aq _ _ _ hy hz hz₀ yz qz
  have xpd := recover bca.1 bπd bpd apd hx hu' hu₀ caX du
  have yqd := recover bcb.1 iα.2.1 bqd aqd hy hv' hz₀ cbY
    (cm _ _ _ _ hv hv' hz hz₀ vz vv qz)
  exact (rt _ _ _ _ hx hy hu' hv' xpd yqd).trans
    (((imageGraph h link).mp vv).2.2 _ _ hu hu' uu).symm

theorem network (c : Context s N W R G A S K U) (bl : Ray.Built s N L O D E W R)
    (sh : Shifts s N W R K V) : ∃ H, Network s W G S H := by
  obtain ⟨M₀,T,st⟩ := c.sheet N
  obtain ⟨H,nd⟩ := nodes c.h c.om W G K U V T
  refine ⟨H,c.fam.2.1,?_,fun _ _ _ _ n => c.normalFacts ((nd _ _ _ _).mp n),?_⟩
  · intro a na
    obtain ⟨X,B,p,nm⟩ := c.normalStart bl st sh na
    exact ⟨X,B,p,(nd _ _ _ _).mpr nm⟩
  · intro a b na nb ab ok
    exact c.interval bl st sh nd ⟨na,nb,ab,ok⟩

end Context
end ZF.Restore
