import ZF.StreamBase

/-! The forward step is injective, with range decided by the two heads.
The backward step is the identity on the complement of that range. -/
namespace ZF.Stream
open Stage Ramsey TreeRec Ultra
variable {M : Type} {s : Str M} {N I x y z p f q g k l i j n m : M}

theorem components (h : Models s) (tx : Point s N (s.pair p f)) :
    Seq s N p ∧ Tuple s N N f := by
  obtain ⟨a,b,eq,ta,tb⟩ := tx
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact ⟨ta,tb⟩

theorem Step.read (h : Models s) (xy : Step s N (s.pair p f) (s.pair q g)) :
    ∃ k, Graph s f s.zero k ∧ Graph s q s.zero k ∧ Follows s N q p ∧ Follows s N f g := by
  obtain ⟨a,b,c,d,k,e,r,parts⟩ := xy
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp r
  exact ⟨k,parts⟩

theorem Step.total (h : Models s) (onat : Omega s N) (tx : Point s N x) :
    ∃ y, Point s N y ∧ Step s N x y := by
  obtain ⟨p,f,rfl,tp,tf⟩ := tx
  obtain ⟨k,ek⟩ := tf.2.1 _ ((onat _).mpr (numZero s))
  obtain ⟨q,tq,eq,qp⟩ := seq_cons h onat tp (Tuple.entry h tf ek).2
  obtain ⟨g,tg,fg⟩ := Ramsey.tail h onat tf
  exact ⟨_,⟨q,g,rfl,tq,tg⟩,p,f,q,g,k,rfl,rfl,ek,eq,qp,fg⟩

theorem Step.unique (h : Models s) (onat : Omega s N) (tx : Point s N x)
    (ty : Point s N y) (tz : Point s N z) (xy : Step s N x y) (xz : Step s N x z) : y = z := by
  obtain ⟨p,f,rfl,_,tf⟩ := tx
  obtain ⟨q,g,rfl,tq,tg⟩ := ty
  obtain ⟨r,d,rfl,tr,td⟩ := tz
  obtain ⟨k,fk,qk,qp,fg⟩ := Step.read h xy
  obtain ⟨l,fl,rl,rp,fd⟩ := Step.read h xz
  obtain rfl := tf.2.2.1 _ _ _ fk fl
  exact h.pair_inj.mpr ⟨Seq.cons_unique h onat tq tr qk rl qp rp,
    Seq.tail_unique h (seq_of_tuple tg) (seq_of_tuple td) fg fd⟩

theorem Step.injective (h : Models s) (onat : Omega s N) (tx : Point s N x)
    (ty : Point s N y) (tz : Point s N z) (xz : Step s N x z) (yz : Step s N y z) : x = y := by
  obtain ⟨p,f,rfl,tp,tf⟩ := tx
  obtain ⟨q,g,rfl,tq,tg⟩ := ty
  obtain ⟨r,d,rfl,tr,_⟩ := tz
  obtain ⟨k,fk,rk,rp,fd⟩ := Step.read h xz
  obtain ⟨l,gl,rl,rq,gd⟩ := Step.read h yz
  obtain rfl := tr.2.2 _ _ _ rk rl
  exact h.pair_inj.mpr ⟨Seq.tail_unique h tp tq rp rq,
    Seq.cons_unique h onat (seq_of_tuple tf) (seq_of_tuple tg) fk gl fd gd⟩

theorem Step.gate (h : Models s) (onat : Omega s N) (tx : Point s N x)
    (ty : Point s N y) (xy : Step s N x y) : Gate s y := by
  obtain ⟨p,f,q,g,k,rfl,rfl,fk,qk,_,fg⟩ := xy
  have tf := (components h tx).2
  have nz := (onat _).mpr (numZero s)
  obtain ⟨l,gl⟩ := (components h ty).2.2.1 _ nz
  obtain ⟨j,sj⟩ := h.adjoin s.zero s.zero
  exact ⟨q,g,k,l,rfl,qk,gl,tf.2.2.2 _ _ _ _ fk ((fg _ _ _ nz sj).mp gl) (succMem sj)⟩

theorem tuple_cons (h : Models s) (onat : Omega s N) (tg : Tuple s N N g)
    (gl : Graph s g s.zero l) (nk : s.mem k N) (kl : s.mem k l) :
    ∃ f, Tuple s N N f ∧ Graph s f s.zero k ∧ Follows s N f g := by
  obtain ⟨f,tf,fk,fg⟩ := seq_cons h onat (seq_of_tuple tg) nk
  refine ⟨f,⟨tf.1,tf.2.1,tf.2.2,?_⟩,fk,fg⟩
  intro i j x y fx fy ij
  have ni := (Seq.entry h tf fx).1
  have nj := (Seq.entry h tf fy).1
  rcases cases_num h onat nj with rfl|⟨b,nb,sb⟩
  · exact (h.empty i ij).elim
  have gy := (fg b j y nb sb).mpr fy
  rcases cases_num h onat ni with rfl|⟨a,na,sa⟩
  · have ex := tf.2.2 _ _ _ fx fk
    subst x
    rcases (numGood h ((onat _).mp nb)).2.1 with eq|lt
    · subst b
      exact tg.2.2.1 _ _ _ gl gy ▸ kl
    · exact (numGood h ((onat _).mp (Tuple.entry h tg gy).2)).1 _ _
        (tg.2.2.2 _ _ _ _ gl gy lt) kl
  · have ab := strip (numGood h ((onat _).mp nb)).1 ((sb _).mp ij).symm (succMem sa)
    exact tg.2.2.2 _ _ _ _ ((fg a i x na sa).mpr fx) gy ab

theorem Gate.preimage (h : Models s) (onat : Omega s N) (ty : Point s N y)
    (gy : Gate s y) : ∃ x, Point s N x ∧ Step s N x y := by
  obtain ⟨q,g,k,l,rfl,qk,gl,kl⟩ := gy
  obtain ⟨tq,tg⟩ := components h ty
  obtain ⟨p,tp,qp⟩ := seq_tail h onat tq
  obtain ⟨f,tf,fk,fg⟩ := tuple_cons h onat tg gl (Seq.entry h tq qk).2 kl
  exact ⟨_,⟨p,f,rfl,tp,tf⟩,p,f,q,g,k,rfl,rfl,fk,qk,qp,fg⟩

def Back (s : Str M) (N y x : M) := Step s N x y ∨ (¬ Gate s y ∧ y = x)

theorem Back.total (h : Models s) (onat : Omega s N) (ty : Point s N y) :
    ∃ x, Point s N x ∧ Back s N y x := by
  by_cases gate : Gate s y
  · obtain ⟨x,tx,xy⟩ := Gate.preimage h onat ty gate
    exact ⟨x,tx,.inl xy⟩
  · exact ⟨y,ty,.inr ⟨gate,rfl⟩⟩

theorem Back.unique (h : Models s) (onat : Omega s N) (tx : Point s N x)
    (ty : Point s N y) (tz : Point s N z) (xy : Back s N x y) (xz : Back s N x z) : y = z := by
  rcases xy with yx|⟨ng,ey⟩ <;> rcases xz with zx|⟨ng',ez⟩
  · exact Step.injective h onat ty tz tx yx zx
  · exact (ng' (Step.gate h onat ty tx yx)).elim
  · exact (ng (Step.gate h onat tz tx zx)).elim
  · exact ey.symm.trans ez

end ZF.Stream
