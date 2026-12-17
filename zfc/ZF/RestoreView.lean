import ZF.RestoreProfile

/-! The data available from the actual graph towers. Two separate inputs
remain here, an upper bound at unskipped levels and multiplicities for
a positive gap. The gap condition is only applied at ranks at least two. -/
namespace ZF.Restore
open Stage Tower Orbit
variable {M : Type} (s : Str M)

def Bounds (N W K : M) :=
  ∀ a X B, Num s a → View s W K N a X B → Embeds s X W

def Gaps (N W G K : M) :=
  ∀ a b D X B Y C O T, Num s a → Num s b → s.mem a b →
    a ≠ s.zero → ¬ Succ s a b → Cut s N a b D →
    View s W K D b X B → View s W K N b Y C →
    Classes s G X B O → Classes s G Y C T → Multiplicities s G B C O T

structure Context (N W R G A S K U : M) : Prop where
  h : Models s
  om : Omega s N
  ag : Ray.Automorphisms s W R G A
  fam : Family s G W A S K
  prof : Profiles s N W G A S K
  comm : CommonRanks s N W G A S K U
  bound : Bounds s N W K
  gap : Gaps s N W G K

variable {s} {N W R G A S K U I D a b X B Y C F P Z : M}
namespace Context

theorem seq (c : Context s N W R G A S K U) (e : Graph s K Z F) :
    Invariant s G W A Z ∧ Sequence s G S Z A F := by
  obtain ⟨_,_,i,eq,seq⟩ := (c.fam.2.2.1 _).mp e
  obtain ⟨rfl,rfl⟩ := c.h.pair_inj.mp eq
  exact ⟨i,seq⟩

theorem rank (c : Context s N W R G A S K U) (na : Num s a)
    (v : View s W K I a X B) : OnRank s G W A S X B := by
  obtain ⟨P,Z,F,n,cp,_,e,ga,vx⟩ := v
  exact ⟨Z,F,n,(c.seq e).1,(c.seq e).2,count_num c.h cp na ga,vx⟩

theorem facts (c : Context s N W R G A S K U) (na : Num s a)
    (v : View s W K I a X B) : Action s G S X B ∧ Fixed s G S X B := by
  obtain ⟨Z,F,n,inv,seq,nn,vx⟩ := c.rank na v
  obtain ⟨_,_,vy,ac,fx,_⟩ := seq.2.1 _ nn
  obtain ⟨rfl,rfl⟩ := eqValue c.h seq nn vx vy
  exact ⟨ac,fx (.inr (c.fam.2.2.2 _ inv).1)⟩

theorem levels (c : Context s N W R G A S K U) (I : M) (na : Num s a) :
    ∃ X B, View s W K I a X B := by
  obtain ⟨P,cp⟩ := counts c.h I
  obtain ⟨Z,F,reg,e,seq,_⟩ := c.prof P (profile c.h c.om cp)
  obtain ⟨n,hn⟩ := cp.2.1 a na
  have ga := (hn n).mpr rfl
  obtain ⟨X,B,vx,_⟩ := seq.2.1 _ (count_num c.h cp na ga)
  exact ⟨X,B,P,Z,F,n,cp,reg,e,ga,vx⟩

lemma synchronized (c : Context s N W R G A S K U) (cp : Counts s I P)
    (reg : Region s W P Z) (e : Graph s K Z F) (v : View s W K I b Y C) :
    ∃ m, Graph s P b m ∧ value s F m Y C := by
  obtain ⟨Q,Z',F',m,cq,reg',e',bm,vy⟩ := v
  obtain rfl := countsEq c.h cp cq
  have zz := c.h.ext (fun t => (reg t).trans (reg' t).symm)
  subst Z'
  obtain rfl := Tower.unique c.h (c.seq e).2 (c.seq e').2
  exact ⟨m,bm,vy⟩

theorem same (c : Context s N W R G A S K U) (na : Num s a)
    (vx : View s W K I a X B) (vy : View s W K I a Y C) : X = Y ∧ B = C := by
  obtain ⟨P,Z,F,n,cp,reg,e,an,vx⟩ := vx
  obtain ⟨m,am,vy⟩ := c.synchronized cp reg e vy
  obtain rfl := (profile c.h c.om cp).2.2 _ _ _ an am
  exact eqValue c.h (c.seq e).2 (count_num c.h cp na an) vx vy

theorem next (c : Context s N W R G A S K U) (nb : Num s b) (ab : s.mem a b)
    (hb : s.mem b I) (gap : ∀ x, s.mem a x → s.mem x b → ¬ s.mem x I)
    (vx : View s W K I a X B) (vy : View s W K I b Y C) : Tower.Next s G S X B Y C := by
  obtain ⟨P,Z,F,n,cp,reg,e,an,vx⟩ := vx
  obtain ⟨m,bm,vy⟩ := c.synchronized cp reg e vy
  exact succession c.h (c.seq e).2.1 (count_num c.h cp (Ray.numLt c.h nb ab) an)
    (consecutive c.h cp nb ab hb gap an bm) vx vy

lemma selected (c : Context s N W R G A S K U) (na : Num s a)
    (vx : View s W K N a X B) : Selected s W U X := by
  have upper := c.bound _ _ _ na vx
  obtain ⟨P,Z,F,n,cp,reg,e,an,vx⟩ := vx
  obtain ⟨Z',F',reg',_,sf,_,sel,_⟩ := c.comm P (profile c.h c.om cp)
  have zz := c.h.ext (fun t => (reg t).trans (reg' t).symm)
  subst Z'
  obtain rfl := Tower.unique c.h (c.seq e).2 sf
  exact (sel _ (count_num c.h cp na an) _ _ vx).mpr upper

theorem matchGap (c : Context s N W R G A S K U) (ok : Usable s a b)
    (cut : Cut s N a b D) (vx : View s W K D b X B) (vy : View s W K N b Y C) :
    ∃ e, Isomorphism s G X B Y C e := by
  obtain ⟨na,nb,ab,good⟩ := ok
  by_cases sc : Succ s a b
  · obtain rfl := cutSame c.h nb sc cut
    obtain ⟨rfl,rfl⟩ := c.same nb vx vy
    exact reflIso c.h _ _ _
  · obtain ⟨_,O,T,co,ct,m⟩ := compareRanks c.h W R G A S X B Y C c.ag
      (c.rank nb vx) (c.rank nb vy)
    exact m (c.gap _ _ _ _ _ _ _ _ _ na nb ab (good.resolve_right sc) sc cut vx vy co ct)

end Context
end ZF.Restore
