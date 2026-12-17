import ZF.RamseyUltra

/-!
# Internal two-sided streams with increasing future

The past is listed in reverse chronological order. Each component is an
actual graph with domain the model's own natural numbers.
-/
namespace ZF.Stream
open Stage Ramsey TreeRec Ultra
variable {M : Type} (s : Str M)

def Seq (N x : M) :=
  (∀ z, s.mem z x → ∃ i a, s.mem i N ∧ s.mem a N ∧ z = s.pair i a) ∧
  (∀ i, s.mem i N → ∃ a, Graph s x i a) ∧
  (∀ i a b, Graph s x i a → Graph s x i b → a = b)

def Point (N x : M) := ∃ p f, x = s.pair p f ∧ Seq s N p ∧ Tuple s N N f
def Index (N I : M) := ∀ x, s.mem x I ↔ Point s N x

/-- For x = (p,f), y = (q,g) this requires q = f(0)::p and g = tail f. -/
def Step (N x y : M) :=
  ∃ p f q g k, x = s.pair p f ∧ y = s.pair q g ∧
    Graph s f s.zero k ∧ Graph s q s.zero k ∧ Follows s N q p ∧ Follows s N f g

def Gate (x : M) :=
  ∃ p f i j, x = s.pair p f ∧ Graph s p s.zero i ∧ Graph s f s.zero j ∧ s.mem i j

def Near (n x y : M) :=
  ∃ p f q g, x = s.pair p f ∧ y = s.pair q g ∧ Prefix s n p q ∧ Prefix s n f g

def Coupled (n x y : M) :=
  ∃ p f q, x = s.pair p f ∧ y = s.pair q f ∧ Prefix s n p q

variable {s} {N I x y z p f q g k l i j n m : M}

theorem seq_of_tuple (tf : Tuple s N N f) : Seq s N f := ⟨tf.1,tf.2.1,tf.2.2.1⟩

theorem Seq.entry (h : Models s) (tx : Seq s N x) (e : Graph s x i k) :
    s.mem i N ∧ s.mem k N := by
  obtain ⟨j,l,nj,nl,eq⟩ := tx.1 _ e
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact ⟨nj,nl⟩

theorem Seq.ext (tx : Seq s N x) (ty : Seq s N y) (h : Models s)
    (eq : ∀ i k, s.mem i N → (Graph s x i k ↔ Graph s y i k)) : x = y := by
  apply h.ext
  intro z
  constructor
  · intro e
    obtain ⟨i,k,ni,_,rfl⟩ := tx.1 _ e
    exact (eq _ _ ni).mp e
  · intro e
    obtain ⟨i,k,ni,_,rfl⟩ := ty.1 _ e
    exact (eq _ _ ni).mpr e

theorem cases_num (h : Models s) (onat : Omega s N) (ni : s.mem i N) :
    i = s.zero ∨ ∃ j, s.mem j N ∧ Succ s j i := by
  obtain ⟨B,hB⟩ : ∃ B, ∀ z, s.mem z B ↔ s.mem z N ∧
      (z = s.zero ∨ ∃ j, s.mem j N ∧ Succ s j z) := by separate_fo h
  have ind : Ind s B := by
    refine ⟨(hB _).mpr ⟨(onat _).mpr (numZero s),.inl rfl⟩,?_⟩
    intro j hj
    have nj := ((hB _).mp hj).1
    obtain ⟨k,sk⟩ := h.adjoin j j
    exact ⟨k,(hB _).mpr ⟨(onat _).mpr (succNum h ((onat _).mp nj) sk),
      .inr ⟨j,nj,sk⟩⟩,sk⟩
  exact ((hB _).mp (((onat _).mp ni) B ind)).2

theorem Seq.tail_unique (h : Models s) (tp : Seq s N p) (tq : Seq s N q)
    (fp : Follows s N f p) (fq : Follows s N f q) : p = q := by
  apply Seq.ext tp tq h
  intro i k ni
  obtain ⟨j,sj⟩ := h.adjoin i i
  exact (fp i j k ni sj).trans (fq i j k ni sj).symm

theorem Seq.cons_unique (h : Models s) (onat : Omega s N) (tp : Seq s N p) (tq : Seq s N q)
    (ep : Graph s p s.zero k) (eq : Graph s q s.zero k)
    (fp : Follows s N p f) (fq : Follows s N q f) : p = q := by
  apply Seq.ext tp tq h
  intro i x ni
  rcases cases_num h onat ni with rfl|⟨j,nj,sj⟩
  · exact ⟨fun e => (tp.2.2 _ _ _ ep e) ▸ eq,fun e => (tq.2.2 _ _ _ eq e) ▸ ep⟩
  · exact (fp j i x nj sj).symm.trans (fq j i x nj sj)

theorem seq_tail (h : Models s) (onat : Omega s N) (tp : Seq s N p) :
    ∃ q, Seq s N q ∧ Follows s N p q := by
  obtain ⟨B,hB⟩ := pairBox h N N
  obtain ⟨q,hq⟩ : ∃ q, ∀ z, s.mem z q ↔ s.mem z B ∧
      ∃ i j x, z = s.pair i x ∧ s.mem i N ∧ Succ s i j ∧ Graph s p j x := by
    separate_fo h
  have spec (i x) : Graph s q i x ↔
      s.mem i N ∧ ∃ j, Succ s i j ∧ Graph s p j x := by
    constructor
    · intro e
      obtain ⟨_,i',j,y,eq,ni,sj,ey⟩ := (hq _).mp e
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
      exact ⟨ni,j,sj,ey⟩
    · rintro ⟨ni,j,sj,ex⟩
      exact (hq _).mpr ⟨hB _ _ ni (Seq.entry h tp ex).2,i,j,x,rfl,ni,sj,ex⟩
  have fol : Follows s N p q := by
    intro i j x ni sj
    refine (spec i x).trans ⟨?_,fun e => ⟨ni,j,sj,e⟩⟩
    rintro ⟨_,k,sk,e⟩
    exact succEq h sk sj ▸ e
  refine ⟨q,⟨?_,?_,?_⟩,fol⟩
  · intro z hz
    obtain ⟨_,i,j,x,eq,ni,_,ex⟩ := (hq _).mp hz
    exact ⟨i,x,ni,(Seq.entry h tp ex).2,eq⟩
  · intro i ni
    obtain ⟨j,sj⟩ := h.adjoin i i
    obtain ⟨x,ex⟩ := tp.2.1 j ((onat _).mpr (succNum h ((onat _).mp ni) sj))
    exact ⟨x,(fol _ _ _ ni sj).mpr ex⟩
  · intro i x y ex ey
    obtain ⟨ni,j,sj,fx⟩ := (spec _ _).mp ex
    exact tp.2.2 _ _ _ fx ((fol _ _ _ ni sj).mp ey)

theorem seq_cons (h : Models s) (onat : Omega s N) (tp : Seq s N p) (nk : s.mem k N) :
    ∃ q, Seq s N q ∧ Graph s q s.zero k ∧ Follows s N q p := by
  obtain ⟨B,hB⟩ := pairBox h N N
  obtain ⟨q,hq⟩ : ∃ q, ∀ z, s.mem z q ↔ s.mem z B ∧
      (z = s.pair s.zero k ∨ ∃ i j x, z = s.pair j x ∧ Succ s i j ∧ Graph s p i x) := by
    separate_fo h
  have zero (x) : Graph s q s.zero x ↔ x = k := by
    constructor
    · intro e
      rcases ((hq _).mp e).2 with eq|⟨i,j,y,eq,sj,_⟩
      · exact (h.pair_inj.mp eq).2
      · have je := (h.pair_inj.mp eq).1
        subst j
        exact (h.empty _ (succMem sj)).elim
    · rintro rfl
      exact (hq _).mpr ⟨hB _ _ ((onat _).mpr (numZero s)) nk,.inl rfl⟩
  have fol : Follows s N q p := by
    intro i j x ni sj
    constructor
    · intro e
      exact (hq _).mpr ⟨hB _ _ ((onat _).mpr (succNum h ((onat _).mp ni) sj))
        (Seq.entry h tp e).2,.inr ⟨i,j,x,rfl,sj,e⟩⟩
    · intro e
      rcases ((hq _).mp e).2 with eq|⟨a,b,y,eq,sb,ey⟩
      · have je := (h.pair_inj.mp eq).1
        subst j
        exact (h.empty _ (succMem sj)).elim
      · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
        exact succInj h sb sj ▸ ey
  have valid (z) (e : s.mem z q) : ∃ i a, s.mem i N ∧ s.mem a N ∧ z = s.pair i a := by
    rcases ((hq _).mp e).2 with eq|⟨i,j,y,eq,sj,ey⟩
    · exact ⟨s.zero,k,(onat _).mpr (numZero s),nk,eq⟩
    · obtain ⟨ni,ny⟩ := Seq.entry h tp ey
      exact ⟨j,y,(onat _).mpr (succNum h ((onat _).mp ni) sj),ny,eq⟩
  refine ⟨q,⟨valid,?_,?_⟩,(zero _).mpr rfl,fol⟩
  · intro i ni
    rcases cases_num h onat ni with rfl|⟨j,nj,sj⟩
    · exact ⟨_,(zero _).mpr rfl⟩
    · obtain ⟨x,ex⟩ := tp.2.1 j nj
      exact ⟨x,(fol j i x nj sj).mp ex⟩
  · intro i x y ex ey
    obtain ⟨a,_,na,_,eq⟩ := valid _ ex
    have ni := (h.pair_inj.mp eq).1.symm ▸ na
    rcases cases_num h onat ni with rfl|⟨j,nj,sj⟩
    · exact ((zero _).mp ex).trans ((zero _).mp ey).symm
    · exact tp.2.2 _ _ _ ((fol j i x nj sj).mpr ex) ((fol j i y nj sj).mpr ey)

theorem index (h : Models s) (N : M) : ∃ I, Index s N I := by
  obtain ⟨B,hB⟩ := pairBox h N N
  obtain ⟨P,hP⟩ := h.power B
  obtain ⟨C,hC⟩ := pairBox h P P
  obtain ⟨I,hI⟩ : ∃ I, ∀ x, s.mem x I ↔ s.mem x C ∧ Point s N x := by separate_fo h
  have sub (p) (tp : Seq s N p) : s.mem p P := by
    apply (hP _).mpr
    intro z e
    obtain ⟨i,x,ni,nx,rfl⟩ := tp.1 _ e
    exact hB _ _ ni nx
  refine ⟨I,fun x => (hI _).trans ⟨And.right,fun tx => ⟨?_,tx⟩⟩⟩
  obtain ⟨p,f,rfl,tp,tf⟩ := tx
  exact hC _ _ (sub _ tp) (sub _ (seq_of_tuple tf))

end ZF.Stream
