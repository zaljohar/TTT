import ZF.RestoreCompose

/-! A set of normalized nodes, bounded using the given single family K
of profiles. Only coordinates on the unskipped tower have to be chosen.
Every other coordinate is forced by the corresponding comparison. -/
namespace ZF.Restore
open Stage Tower Orbit
variable {M : Type} (s : Str M)

def Normal (N W G K U V T a X A p : M) :=
  Num s a ∧ CleanBij s W X p ∧
  ∃ I X₀ F Y B c d J f, Full s N I a ∧ Sheet s W K I X₀ F ∧ value s F a X A ∧
    value s T a Y B ∧ Graph s U Y c ∧ Mark s V I a d ∧
    Trace s G W F T d J a ∧ Graph s J a f ∧ Align s W X Y c f p

def Nodes (N W G K U V T L : M) :=
  ∀ a X A p, Node s L a X A p ↔ Normal s N W G K U V T a X A p

variable {s} {N W R K G S U A I P X Y Z F T a b n m i B C p J L O D E V M₀ : M}

lemma box (h : Models s) (K : M) :
    ∃ H, ∀ X F n Y B, Graph s K X F → value s F n Y B → s.mem Y H ∧ s.mem B H := by
  obtain ⟨V,hv⟩ := Select.factors h K
  obtain ⟨U,hu⟩ := h.union V
  obtain ⟨R,hr⟩ := Select.factors h U
  obtain ⟨P,hp⟩ := Select.factors h R
  refine ⟨P,?_⟩
  intro X F n Y B e v
  have hm : Graph s U n (s.pair Y B) := (hu _).mpr ⟨F,(hv _ _ e).2,v⟩
  exact hp _ _ (hr _ _ hm).2

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

lemma nodes (h : Models s) (om : Omega s N) (W G K U V T : M) :
    ∃ L, Nodes s N W G K U V T L := by
  obtain ⟨H,bx⟩ := box h K
  obtain ⟨P,hp⟩ := Select.bound h W H
  obtain ⟨B,hb⟩ := TreeRec.pairBox h H P
  obtain ⟨C,hc⟩ := TreeRec.pairBox h H B
  obtain ⟨Z,hz⟩ := TreeRec.pairBox h N C
  obtain ⟨L,hl⟩ : ∃ L, ∀ t, s.mem t L ↔ s.mem t Z ∧
    ∃ a X A p, t = s.pair a (s.pair X (s.pair A p)) ∧ Normal s N W G K U V T a X A p := by
    separate_fo h
  refine ⟨L,?_⟩
  intro a X A p
  refine (hl _).trans ⟨?_,fun norm => ⟨?_,a,X,A,p,rfl,norm⟩⟩
  · rintro ⟨_,_,_,_,_,eq,nd⟩
    obtain ⟨rfl,e⟩ := h.pair_inj.mp eq
    obtain ⟨rfl,e'⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
    exact nd
  · obtain ⟨na,cp,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,e⟩,v,_⟩ := norm
    obtain ⟨xh,ah⟩ := bx _ _ _ _ _ e v
    exact hz _ _ ((om _).mpr na) (hc _ _ xh (hb _ _ ah (hp _ _ xh cp)))

namespace Context

lemma normalFacts (c : Context s N W R G A S K U) (nm : Normal s N W G K U V T a X B p) :
    Action s G S X B ∧ Fixed s G S X B ∧ Bij s W X p := by
  obtain ⟨na,bp,_,_,_,_,_,_,_,_,_,fi,sf,vx,_⟩ := nm
  have f := c.facts na (viewFull c.h sf fi na vx)
  exact ⟨f.1,f.2,bp.1⟩

lemma normalStart (c : Context s N W R G A S K U) (built : Ray.Built s N L O D E W R)
    (st : Sheet s W K N M₀ T) (sh : Shifts s N W R K V) (na : Num s a) :
    ∃ X B p, Normal s N W G K U V T a X B p := by
  have fn := full c.h c.om na
  obtain ⟨d,md⟩ := sh.1 _ _ _ _ _ _ na fn st st
  obtain ⟨J,tj⟩ := c.trace built st st na (sh.2.1 _ _ _ _ _ _ _ na fn st st md)
  obtain ⟨X,B,Y,C,f,u,vx,vy,gf,bf,_⟩ := tj.2 _ na (.inl rfl)
  obtain ⟨z,bz,uz⟩ := c.selected na (viewFull c.h st fn na vy)
  obtain ⟨p,bp,al⟩ := cleanAlign c.h bz.1 bf
  exact ⟨X,B,p,na,bp,N,M₀,T,Y,C,z,d,J,f,fn,st,vx,vy,(uz _).mpr rfl,md,tj,gf,al⟩

end Context

/-- A single interval relation, in cut-list coordinates. -/
def Rel (s : Str M) (W X Y p q t : M) :=
  ∀ x y u v, s.mem x W → s.mem y W → s.mem u X → s.mem v Y →
    Graph s p x u → Graph s q y v → (Graph s t x y ↔ s.mem u v)

lemma relation {q : M} (h : Models s) (bp : Bij s W X p) (bq : Bij s W Y q) :
    ∃ t, Rel s W X Y p q t := by
  obtain ⟨P,hP⟩ := TreeRec.pairBox h W W
  obtain ⟨t,ht⟩ : ∃ t, ∀ z, s.mem z t ↔ s.mem z P ∧
    ∃ x y u v, z = s.pair x y ∧ s.mem u X ∧ s.mem v Y ∧
      Graph s p x u ∧ Graph s q y v ∧ s.mem u v := by separate_fo h
  refine ⟨t,?_⟩
  intro x y u v hx hy hu hv xu yv
  refine (ht _).trans ⟨?_,fun m => ⟨hP _ _ hx hy,x,y,u,v,rfl,hu,hv,xu,yv,m⟩⟩
  rintro ⟨_,_,_,u',v',e,hu',hv',xu',yv',m⟩
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  obtain rfl := bp.2.2.1 _ _ _ hx hu hu' xu xu'
  obtain rfl := bq.2.2.1 _ _ _ hy hv hv' yv yv'
  exact m

end ZF.Restore
