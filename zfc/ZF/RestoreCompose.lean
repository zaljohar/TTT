import ZF.RestorePath

/-! Composition of comparisons through an arbitrary common prefix.
Only the vertex equation is used as a hypothesis. -/
namespace ZF.Restore
open Stage Tower Orbit
variable {M : Type} (s : Str M)

def Coherent (F T H J L R i : M) :=
  ∀ X A Y B Z C p q r, value s F i X A → value s T i Y B → value s H i Z C →
    Graph s J i p → Graph s L i q → Graph s R i r → Follows s X Y Z p q r

variable {s} {G S X Y Z U V W A B C D E K F T H J L R n i j p q r f g k : M}

lemma imageCompose (h : Models s) (bp : Bij s X Y p) (bq : Bij s Y Z q)
    (bk : Bij s U W k) (sub : ∀ t, s.mem t W → Tower.Sub s t Z)
    (mul : Follows s X Y Z p q r)
    (ip : Images s X Y U V p f) (iq : Images s Y Z V W q g) (ir : Images s X Z U W r k) :
    Follows s U V W f g k := by
  intro x y z hx _ hz xy yz
  have mp := ((imageGraph h ip).mp xy).2.2
  have mq := ((imageGraph h iq).mp yz).2.2
  obtain ⟨w,hw,xw⟩ := bk.1 _ hx
  have mr := ((imageGraph h ir).mp xw).2.2
  have eq : z = w := by
    apply h.ext
    intro a
    by_cases ha : s.mem a Z
    · obtain ⟨b,hb,ba⟩ := bq.2.1 _ ha
      obtain ⟨c,hc,cb⟩ := bp.2.1 _ hb
      exact (mq _ _ hb ha ba).symm.trans ((mp _ _ hc hb cb).symm.trans
        (mr _ _ hc ha (mul _ _ _ hc hb ha cb ba)))
    · exact ⟨fun e => (ha (sub _ hz _ e)).elim,fun e => (ha (sub _ hw _ e)).elim⟩
  exact eq.symm ▸ xw

lemma linkImages {P Q : M} (h : Models s)
    (sf : Sequence s G S X A F) (st : Sequence s G S Y A T)
    (tr : Trace s G W F T p J n) (ni : Num s i) (sj : Succ s i j)
    (vx : value s F i U B) (vy : value s T i V C)
    (vp : value s F j P D) (vq : value s T j Q E)
    (gf : Graph s J i f) (gg : Graph s J j g) : Images s U V P Q f g :=
  (stepIff h sf st ni sj vx vy vp vq).mp ((tr.1.2.2.2 _ _ _ _ ni sj gf).mp gg)

set_option maxHeartbeats 5000000
set_option maxRecDepth 15000

theorem composeThrough {m : M} (h : Models s)
    (sf : Sequence s G S X A F) (st : Sequence s G S Y A T) (sh : Sequence s G S Z A H)
    (tj : Trace s G W F T p J m) (tl : Trace s G W T H q L n)
    (tr : Trace s G W F H r R n) (nn : Num s n) (sm : Succ s n m)
    (base : Follows s X Y Z p q r) : Coherent s F T H J L R n := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨P,hP⟩ : ∃ P, ∀ i, s.mem i P ↔ s.mem i N ∧
      (Up s n i → Coherent s F T H J L R i) := by separate_fo h
  suffices hp : s.mem n P from ((hP _).mp hp).2 (.inl rfl)
  apply nn
  refine ⟨(hP _).mpr ⟨(hN _).mpr (numZero s),?_⟩,?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ vx vy vz gp gq gr
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp ((sf.1.2.2.1 _).mp vx)
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp ((st.1.2.2.1 _).mp vy)
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp ((sh.1.2.2.1 _).mp vz)
    obtain rfl := (tj.1.2.2.1 _).mp gp
    obtain rfl := (tl.1.2.2.1 _).mp gq
    obtain rfl := (tr.1.2.2.1 _).mp gr
    exact base
  intro i hi
  obtain ⟨im,ih⟩ := (hP _).mp hi
  have ni := (hN _).mp im
  obtain ⟨j,sj⟩ := h.adjoin i i
  have nj := succNum h ni sj
  refine ⟨j,(hP _).mpr ⟨(hN _).mpr nj,?_⟩,sj⟩
  intro le X' A' Y' B' Z' C' f g k vx vy vz gf gg gk
  have lt := strip (numGood h nn).1 le (succMem sj)
  obtain ⟨P,D,vp,_⟩ := sf.2.1 _ ni
  obtain ⟨Q,E,vq,_⟩ := st.2.1 _ ni
  obtain ⟨U,B,vu,_⟩ := sh.2.1 _ ni
  obtain ⟨a,ha⟩ := tj.1.2.1 _ ni
  obtain ⟨b,hb⟩ := tl.1.2.1 _ ni
  obtain ⟨c,hc⟩ := tr.1.2.1 _ ni
  have ga := (ha _).mpr rfl
  have gb := (hb _).mpr rfl
  have gc := (hc _).mpr rfl
  have ba := (atTrace h sf st tj ni (.inr (promote sm (.inr lt))) vp vq ga).1
  have bb := (atTrace h st sh tl ni (.inr lt) vq vu gb).1
  have bk := (atTrace h sf sh tr nj le vx vz gk).1
  have nx := succession h sh.1 ni sj vu vz
  exact imageCompose h ba bb bk (fun _ e => ((nx.1 _).mp e).1)
    (ih (.inr lt) _ _ _ _ _ _ _ _ _ vp vq vu ga gb gc)
    (linkImages h sf st tj ni sj vp vq vx vy ga gf)
    (linkImages h st sh tl ni sj vq vu vy vz gb gg)
    (linkImages h sf sh tr ni sj vp vu vx vz gc gk)

end ZF.Restore
