import ZF.StabLeast
import ZF.RadiusBalls

/-! Internal finite tuples of pairwise nonadjacent test vertices.
The same test colours are used at every choice of the forbidden set. -/
namespace ZF.Stab
open Stage Ray Tower
variable {M : Type} (s : Str M)

def Above (x y : M) := ∃ i k l, Position s x i k ∧ Succ s k l ∧ Col s y (Base s i l)

def Test (E D w q : M) := Above s w q ∧
  ∀ y, s.mem y D → (Edge s E q y ↔ y = w)

def Independent (E T : M) := ∀ x y, s.mem x T → s.mem y T → ¬ Edge s E x y

def Tuple (W E U F D Q T : M) :=
  Tower.Fin s W T ∧ Tower.Sub s T U ∧ Independent s E T ∧
  (∀ q, s.mem q T → ¬ s.mem q D) ∧
  (∀ w, s.mem w F → ∃ q, Graph s Q w q) ∧
  (∀ w q, Graph s Q w q → s.mem w F ∧ s.mem q T ∧ Test s E D w q) ∧
  ∀ w v q p, Graph s Q w q → Graph s Q v p → (w = v ↔ q = p)

variable {s} {N L C R J W E U V n F D x y z : M}

lemma Above.col (a : Above s x y) (h : Models s) (b : Above s x z) :
    ∀ c, Col s y c ↔ Col s z c := by
  obtain ⟨i,k,l,px,kl,cy⟩ := a
  obtain ⟨i',k',l',px',kl',cz⟩ := b
  obtain ⟨rfl,rfl⟩ := px.unique h px'
  obtain rfl := succEq h kl kl'
  exact fun _ => ⟨fun e => cy.unique h e ▸ cz,fun e => cz.unique h e ▸ cy⟩

lemma fresh_test (h : Models s) (b : Built s N L C R J W E) (t : Tail s W U)
    (wd : Widen s W n U V) (fd : Tower.Fin s W D) (xv : s.mem x V) :
    ∃ q, s.mem q U ∧ ¬s.mem q D ∧ Test s E D x q := by
  obtain ⟨xw,i,k,l,y,px,kl,py,yu⟩ := (wd _).mp xv
  obtain ⟨j,v,ni,nk,px'⟩ := b.position xw
  obtain ⟨rfl,rfl⟩ := px.unique h px'
  obtain ⟨d,hd⟩ := h.pairing x x
  obtain ⟨q,qw,cq,qn,inc⟩ := freshPoint h b D d _ fd (b.base ni (succNum h nk kl))
  refine ⟨q,t.2 y q i l l yu qw py ⟨_,cq,.inl rfl⟩ (.inl rfl),qn,⟨i,k,l,px,kl,cq⟩,?_⟩
  intro z hz
  obtain ⟨_,_,_,_,a,ca,_⟩ := b.position (fd.1 _ hz)
  rw [inc z a hz ca,hd,or_self]
  refine ⟨And.right,fun e => ⟨?_,e⟩⟩
  subst z
  obtain ⟨c,hc,ac⟩ := px
  obtain rfl := hc.unique h ca
  exact ⟨i,l,k,.inl rfl,ac,.inr kl⟩

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

lemma tuple (h : Models s) (b : Built s N L C R J W E) (t : Tail s W U)
    (wd : Widen s W n U V) (fd : Tower.Fin s W D)
    (ff : Tower.Fin s W F) (fv : Tower.Sub s F V) (fs : Tower.Sub s F D) :
    ∃ Q T, Tuple s W E U F D Q T := by
  obtain ⟨P,hp⟩ := h.power W
  obtain ⟨I,hi⟩ : ∃ I, ∀ B, s.mem B I ↔ s.mem B P ∧
    (Tower.Sub s B V → Tower.Sub s B D → ∃ Q T, Tuple s W E U B D Q T) := by separate_fo h
  suffices e : s.mem F I from ((hi _).mp e).2 fv fs
  apply ff.2 I
  · have nil (u v) (e : Graph s s.zero u v) : False := h.empty _ e
    exact (hi _).mpr ⟨(hp _).mpr (fin0 h W).1,fun _ _ =>
      ⟨s.zero,s.zero,fin0 h W,(fin0 h U).1,fun _ _ e => (h.empty _ e).elim,
        fun _ e => (h.empty _ e).elim,fun _ e => (h.empty _ e).elim,
        fun _ _ e => (nil _ _ e).elim,fun _ _ _ _ e => (nil _ _ e).elim⟩⟩
  intro B x Z bi xw ad
  obtain ⟨bp,ob⟩ := (hi _).mp bi
  refine (hi _).mpr ⟨(hp _).mpr ?_,?_⟩
  · intro y e
    rcases (ad _).mp e with d|rfl
    · exact (hp _).mp bp _ d
    · exact xw
  intro zv zd
  have bz : Tower.Sub s B Z := fun _ e => (ad _).mpr (.inl e)
  obtain ⟨Q,T,tu⟩ := ob (fun _ e => zv _ (bz _ e)) (fun _ e => zd _ (bz _ e))
  by_cases xb : s.mem x B
  · have eq : Z = B := h.ext fun y =>
      ⟨fun e => ((ad _).mp e).elim id (fun eq => eq.symm ▸ xb),bz y⟩
    exact ⟨Q,T,eq.symm ▸ tu⟩
  obtain ⟨ft,ut,it,dt,dom,bnd,funct⟩ := tu
  obtain ⟨K,fk,dk,tk⟩ := finUnion h fd ft
  obtain ⟨q,qu,qn,aq,inc⟩ := fresh_test h b t wd fk (zv _ ((ad _).mpr (.inr rfl)))
  have qw := t.1 _ qu
  have qt : ¬s.mem q T := fun e => qn (tk _ e)
  have no (p) (pt : s.mem p T) : ¬Edge s E q p := by
    intro ed
    have px := (inc p (tk _ pt)).mp ed
    have xD := zd _ ((ad _).mpr (.inr rfl))
    exact dt _ pt (px.symm ▸ xD)
  obtain ⟨T',ht⟩ := h.adjoin T q
  obtain ⟨Q',hq⟩ := h.adjoin Q (s.pair x q)
  have ci (w p) (e : Graph s Q' w p) : Graph s Q w p ∨ w = x ∧ p = q :=
    ((hq _).mp e).imp_right h.pair_inj.mp
  refine ⟨Q',T',finIns ft qw ht,?_,?_,?_,?_,?_,?_⟩
  · intro y e
    rcases (ht _).mp e with d|rfl
    · exact ut _ d
    · exact qu
  · intro y z hy hz
    rcases (ht _).mp hy with d|rfl <;> rcases (ht _).mp hz with e|rfl
    · exact it _ _ d e
    · exact fun ed => no _ d (edge_symm h b.edges ed)
    · exact no _ e
    · exact noLoop h b qw
  · intro y e
    rcases (ht _).mp e with d|rfl
    · exact dt _ d
    · exact fun d => qn (dk _ d)
  · intro y e
    rcases (ad _).mp e with d|rfl
    · obtain ⟨p,yp⟩ := dom y d
      exact ⟨p,(hq _).mpr (.inl yp)⟩
    · exact ⟨q,(hq _).mpr (.inr rfl)⟩
  · intro y p yp
    rcases ci _ _ yp with e|⟨rfl,rfl⟩
    · obtain ⟨yb,pt,ts⟩ := bnd _ _ e
      exact ⟨bz _ yb,(ht _).mpr (.inl pt),ts⟩
    · exact ⟨(ad _).mpr (.inr rfl),(ht _).mpr (.inr rfl),aq,fun y e => inc y (dk _ e)⟩
  · intro w v p r wp vr
    rcases ci _ _ wp with e|⟨rfl,rfl⟩ <;> rcases ci _ _ vr with d|⟨e1,e2⟩
    · exact funct _ _ _ _ e d
    · subst v r
      exact iff_of_false (fun eq => xb (eq ▸ (bnd _ _ e).1))
        (fun eq => qt (eq ▸ (bnd _ _ e).2.1))
    · exact iff_of_false (fun eq => xb (eq.symm ▸ (bnd _ _ d).1))
        (fun eq => qt (eq.symm ▸ (bnd _ _ d).2.1))
    · exact iff_of_true e1.symm e2.symm

end ZF.Stab
