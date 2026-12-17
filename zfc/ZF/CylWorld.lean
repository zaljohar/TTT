import ZF.Cylinder
import ZF.RankOrder

/-!
# Typed factors indexed by streams

Convert the future stream on finite ordinals to a selection on the paired
numerals. The table at a world is uniquely determined, even on malformed
inputs, so Replacement collects the family without any coherence choice.
-/
namespace ZF.Cyl
open Stage Ultra Product Code TreeRec
variable {M : Type} (s : Str M)

def ValueAt (N Z t k x : M) :=
  ∃ i j, s.mem i N ∧ s.mem j N ∧ Graph s Z i k ∧ Graph s t i j ∧ Graph s Z j x

def Table (N Z X E t B : M) :=
  ∀ z, s.mem z B ↔ ∃ k l x y a d, z = c s (c s k l) (c s x y) ∧
    s.mem x X ∧ s.mem y X ∧ ValueAt s N Z t k a ∧ ValueAt s N Z t l d ∧ Iter.edge s E a d x y

def Tails (b I X V S : M) :=
  ∀ i j A B k l x y, s.mem i I → Graph s S i j → Graph s V i A → Graph s V j B →
    (store s b).num k → (store s b).num l → s.mem x X → s.mem y X →
    (Iter.edge s A (su s k) (su s l) x y ↔ Iter.edge s B k l x y)

variable {s} {N Z t b k a x y l d X E H I G U S D T B : M}

theorem value_exists (h : Models s) (onat : Omega s N) (iz : Ranks.Iso s b Z)
    (tt : Ramsey.Tuple s N N t) (nk : (store s b).num k) :
    ∃ a, ValueAt s N Z t k a := by
  obtain ⟨i,ni,ik⟩ := iz.2.2.1 k nk
  obtain ⟨j,ij⟩ := tt.2.1 i ((onat _).mpr ni)
  have jn := (Ramsey.Tuple.entry h tt ij).2
  obtain ⟨v,hv⟩ := iz.1.2.1 _ ((onat _).mp jn)
  exact ⟨v,i,j,(onat _).mpr ni,jn,ik,ij,(hv _).mpr rfl⟩

theorem value_eq (onat : Omega s N) (iz : Ranks.Iso s b Z)
    (tt : Ramsey.Tuple s N N t) {d : M} (va : ValueAt s N Z t k a)
    (vd : ValueAt s N Z t k d) : a = d := by
  obtain ⟨i,j,ni,nj,ik,ij,ja⟩ := va
  obtain ⟨p,q,np,nq,pk,pq,qd⟩ := vd
  obtain rfl := (iz.2.2.2 _ _ _ _ ((onat _).mp ni) ((onat _).mp np) ik pk).1.mpr rfl
  obtain rfl := tt.2.2.1 _ _ _ ij pq
  exact (iz.2.2.2 _ _ _ _ ((onat _).mp nj) ((onat _).mp nq) ja qd).1.mp rfl

theorem encoded_selection (h : Models s) (onat : Omega s N) (iz : Ranks.Iso s b Z)
    (sy : Syntax s (store s b) H) (tt : Ramsey.Tuple s N N t) :
    ∃ r, Selection s b r ∧ ∀ i j, Graph s r i j ↔ ValueAt s N Z t i j := by
  obtain ⟨A,ha⟩ := pairBox h H H
  obtain ⟨r,hr⟩ : ∃ r, ∀ z, s.mem z r ↔ s.mem z A ∧
      ∃ i j, z = s.pair i j ∧ ValueAt s N Z t i j := by separate_fo h
  have num {i j} (v : ValueAt s N Z t i j) : (store s b).num i ∧ (store s b).num j := by
    obtain ⟨u,w,nu,nw,ui,_,wj⟩ := v
    exact ⟨iz.2.1 _ _ ((onat _).mp nu) ui,iz.2.1 _ _ ((onat _).mp nw) wj⟩
  have gr (i j) : Graph s r i j ↔ ValueAt s N Z t i j := by
    refine (hr _).trans ⟨?_,fun v => ⟨ha _ _ (sy.2.2.2.2.1 _ (num v).1)
      (sy.2.2.2.2.1 _ (num v).2),i,j,rfl,v⟩⟩
    rintro ⟨_,u,w,e,v⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact v
  refine ⟨r,⟨?_,?_,?_,?_⟩,gr⟩
  · intro z hz
    obtain ⟨_,i,j,e,v⟩ := (hr _).mp hz
    exact ⟨i,j,(num v).1,(num v).2,e⟩
  · intro i ni
    obtain ⟨j,v⟩ := value_exists h onat iz tt ni
    exact ⟨j,(num v).2,(gr _ _).mpr v⟩
  · exact fun i j k ij ik => value_eq onat iz tt ((gr _ _).mp ij) ((gr _ _).mp ik)
  · intro k l a d ka ld kl
    obtain ⟨i,j,ni,nj,ik,ij,ja⟩ := (gr _ _).mp ka
    obtain ⟨p,q,np,nq,pl,pq,qd⟩ := (gr _ _).mp ld
    have ip := (iz.2.2.2 _ _ _ _ ((onat _).mp ni) ((onat _).mp np) ik pl).2.mpr kl
    exact (iz.2.2.2 _ _ _ _ ((onat _).mp nj) ((onat _).mp nq) ja qd).2.mp
      (tt.2.2.2 _ _ _ _ ij pq ip)

theorem table (h : Models s) (onat : Omega s N) (iz : Ranks.Iso s b Z)
    (sy : Syntax s (store s b) H) (X E t : M) :
    ∃ B, Table s N Z X E t B := by
  obtain ⟨C,hc⟩ := pairBox h H H
  obtain ⟨D,hd⟩ := pairBox h X X
  obtain ⟨A,ha⟩ := pairBox h C D
  obtain ⟨B,hb⟩ : ∃ B, ∀ z, s.mem z B ↔ s.mem z A ∧
    ∃ k l x y a d, z = c s (c s k l) (c s x y) ∧
      s.mem x X ∧ s.mem y X ∧ ValueAt s N Z t k a ∧ ValueAt s N Z t l d ∧ Iter.edge s E a d x y := by
    separate_fo h
  refine ⟨B,fun z => (hb z).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨k,l,x,y,a,d,rfl,hx,hy,⟨i,_,ni,_,ik,_⟩,⟨j,_,nj,_,jl,_⟩,_⟩ := e
  exact ha _ _ (hc _ _ (sy.2.2.2.2.1 _ (iz.2.1 _ _ ((onat _).mp ni) ik))
      (sy.2.2.2.2.1 _ (iz.2.1 _ _ ((onat _).mp nj) jl))) (hd _ _ hx hy)

theorem Table.edge (tab : Table s N Z X E t B) (h : Models s) (onat : Omega s N)
    (iz : Ranks.Iso s b Z) (tt : Ramsey.Tuple s N N t) (ka : ValueAt s N Z t k a)
    (ld : ValueAt s N Z t l d) (hx : s.mem x X) (hy : s.mem y X) :
    Iter.edge s B k l x y ↔ Iter.edge s E a d x y := by
  refine (tab _).trans ⟨?_,fun e => ⟨k,l,x,y,a,d,rfl,hx,hy,ka,ld,e⟩⟩
  rintro ⟨p,q,u,v,r,w,e,_,_,pr,qw,ed⟩
  obtain ⟨e₁,e₂⟩ := h.pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e₁
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e₂
  obtain rfl := value_eq onat iz tt ka pr
  obtain rfl := value_eq onat iz tt ld qw
  exact ed
end ZF.Cyl
