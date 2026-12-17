import ZF.RestoreBridge
import ZF.RadiusPath

/-! Comparing the actual towers from vertex diagrams on the balls.
The only maps supplied by the geometric input act on vertices. -/
namespace ZF.Restore
open Stage Tower Orbit
variable {M : Type} (s : Str M)

def Sheet (W K I X F : M) := ∃ P, Counts s I P ∧ Region s W P X ∧ Graph s K X F

def Translate (W R X Y n p : M) :=
  Ray.Forward s W R p ∧ ∃ H J q, Ray.Balls s W X H ∧ Ray.Balls s W Y J ∧
    Ray.Reverse s p q ∧ Ray.Matches s H J p q n

def TravelAt (G W F T p J i : M) :=
  ∃ X A Y B f U, value s F i X A ∧ value s T i Y B ∧ Graph s J i f ∧
    Bij s X Y f ∧ Ray.Local s G W U X A ∧ Ray.Travel s G W U p X A Y B f

def Trace (G W F T p J n : M) :=
  Iterates s p (ImageStep s F T) J ∧
  ∀ i, Num s i → Up s n i → TravelAt s G W F T p J i

def Mark (V I a p : M) := Graph s V (s.pair I a) p

/-- A family of vertex shifts. For each positive gap there must be
one fixed translation d for the cut list. A right-hand shift q is
reused for I → D. The last equality concerns vertices only. -/
def Shifts (N W R K V : M) :=
  (∀ I a X F Y T, Num s a → Full s N I a → Sheet s W K I X F →
    Sheet s W K N Y T → ∃ p, Mark s V I a p) ∧
  (∀ I a X F Y T p, Num s a → Full s N I a → Sheet s W K I X F →
    Sheet s W K N Y T → Mark s V I a p → Translate s W R X Y a p) ∧
  ∀ a b n D J I X F Y T Z H d q, Usable s a b → Succ s a n →
    Full s N J b → Cut s N a b D → Cut s J a b I →
    Sheet s W K I X F → Sheet s W K D Y T → Sheet s W K N Z H →
    Mark s V D a d → Mark s V J b q →
    Translate s W R X Y n q ∧ ∃ r, Mark s V I a r ∧ Follows s X Y Z q d r

variable {s} {N W R K G S U A I P X Y Z F T a b n m i B C p J L O D E : M}

lemma countFull (h : Models s) (cp : Counts s I P) (fi : Full s N I a)
    (na : Num s a) : Graph s P a a := by
  obtain ⟨T,hT⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ i, s.mem i Z ↔ s.mem i T ∧
    (Up s a i → Graph s P i i) := by separate_fo h
  suffices hz : s.mem a Z from ((hZ _).mp hz).2 (.inl rfl)
  apply na
  refine ⟨(hZ _).mpr ⟨(hT _).mpr (numZero s),fun _ => (cp.2.2.1 _).mpr rfl⟩,?_⟩
  intro i hi
  obtain ⟨it,ih⟩ := (hZ _).mp hi
  have ni := (hT _).mp it
  obtain ⟨j,sj⟩ := h.adjoin i i
  refine ⟨j,(hZ _).mpr ⟨(hT _).mpr (succNum h ni sj),?_⟩,sj⟩
  intro ja
  have ii := ih (.inr (strip (numGood h na).1 ja (succMem sj)))
  exact (cp.2.2.2 _ _ _ _ ni sj ii).mpr ⟨j,sj,.inl ⟨fi.2.1 _ ja,sj⟩⟩

lemma countCut (h : Models s) (cp : Counts s I P) (fj : Full s N J b)
    (ci : Cut s J a b I) (ok : Usable s a b) (sn : Succ s a n) : Graph s P b n := by
  obtain ⟨m,hm⟩ := cp.2.1 _ ok.2.1
  have bm := (hm _).mpr rfl
  have hb := (ci _).mpr ⟨fj.2.1 _ (.inl rfl),fun e => h.mem_irrefl _ e.2⟩
  have sm := consecutive h cp ok.2.1 ok.2.2.1 hb
    (fun _ ax xb xi => ((ci _).mp xi).2 ⟨ax,xb⟩)
    (countFull h cp (cutFull h fj ok ci) ok.1) bm
  exact (hm _).mpr (succEq h sn sm)

lemma viewFull (h : Models s) (sf : Sheet s W K I X F) (fi : Full s N I a)
    (na : Num s a) (v : value s F a Y B) : View s W K I a Y B := by
  obtain ⟨P,cp,reg,e⟩ := sf
  exact ⟨P,X,F,a,cp,reg,e,countFull h cp fi na,v⟩

lemma viewCut (h : Models s) (sf : Sheet s W K I X F) (fj : Full s N J b)
    (ci : Cut s J a b I) (ok : Usable s a b) (sn : Succ s a n)
    (v : value s F n Y B) : View s W K I b Y B := by
  obtain ⟨P,cp,reg,e⟩ := sf
  exact ⟨P,X,F,n,cp,reg,e,countCut h cp fj ci ok sn,v⟩

namespace Context
lemma sheet (c : Context s N W R G A S K U) (I : M) : ∃ X F, Sheet s W K I X F := by
  obtain ⟨P,cp⟩ := counts c.h I
  obtain ⟨X,F,r,e,_⟩ := c.prof P (profile c.h c.om cp)
  exact ⟨X,F,P,cp,r,e⟩

lemma fromSheet (c : Context s N W R G A S K U) (sf : Sheet s W K I X F) :
    Sequence s G S X A F := by
  obtain ⟨_,_,_,e⟩ := sf
  exact (c.seq e).2

lemma seen (c : Context s N W R G A S K U) (sf : Sheet s W K I X F) (na : Num s a)
    (fi : Full s N I a) (v : View s W K I a Y B) : value s F a Y B := by
  obtain ⟨P,cp,reg,e⟩ := sf
  obtain ⟨n,an,vn⟩ := c.synchronized cp reg e v
  obtain rfl := (profile c.h c.om cp).2.2 _ _ _ (countFull c.h cp fi na) an
  exact vn

set_option maxHeartbeats 4000000

theorem trace (c : Context s N W R G A S K U) (built : Ray.Built s N L O D E W R)
    (sf : Sheet s W K I X F) (st : Sheet s W K J Y T)
    (nn : Num s n) (tr : Translate s W R X Y n p) : ∃ H, Trace s G W F T p H n := by
  have seq := c.fromSheet sf
  have seq' := c.fromSheet st
  obtain ⟨_,_,reg,_⟩ := sf
  obtain ⟨_,_,reg',_⟩ := st
  have tx := Ray.regionTail c.h reg
  have ty := Ray.regionTail c.h reg'
  obtain ⟨fw,A',B',q,ax,ay,rv,mt⟩ := tr
  obtain ⟨H,H',it,_,lev⟩ := Ray.path c.h built c.ag c.fam.1 tx ty ax ay seq seq' fw.1 rv nn mt
  refine ⟨H,it,?_⟩
  intro i ni le
  obtain ⟨u,v,x,b,y,d,f,g,hu,_,vx,vy,gf,_,bi,_,tv,_⟩ := lev _ ni le
  exact ⟨x,b,y,d,f,u,vx,vy,gf,bi,Ray.localize c.h built c.ag c.fam.1 tx seq ax ni hu vx,tv⟩

end Context

theorem atTrace {Y' B' f : M} (h : Models s)
    (sf : Sequence s G S X A F) (st : Sequence s G S Z A T)
    (tr : Trace s G W F T p J n) (ni : Num s i) (le : Up s n i)
    (vx : value s F i Y B) (vy : value s T i Y' B') (gf : Graph s J i f) :
    Bij s Y Y' f ∧ ∃ U, Ray.Local s G W U Y B ∧ Ray.Travel s G W U p Y B Y' B' f := by
  obtain ⟨_,_,_,_,_,u,vx',vy',gf',rest⟩ := tr.2 _ ni le
  obtain ⟨rfl,rfl⟩ := eqValue h sf ni vx vx'
  obtain ⟨rfl,rfl⟩ := eqValue h st ni vy vy'
  obtain ⟨w,hw⟩ := tr.1.2.1 _ ni
  obtain rfl := ((hw _).mp gf).trans ((hw _).mp gf').symm
  exact ⟨rest.1,u,rest.2⟩

end ZF.Restore
