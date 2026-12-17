import ZF.CountPair
import ZF.BethLimit

/-! An internal pairing of the natural numbers. The code of (0,y) is
2y. The code of (x+1,y) is twice the previous code plus one. -/
namespace ZF.Orbit.NumPair
open Tower Stage
variable {M : Type} (s : Str M)

def Twice (_ a b : M) := ∃ c, Succ s a c ∧ Succ s c b
def Doubles (D : M) := Iterates s s.zero (Twice s) D
def Gap (D i : M) :=
  ∀ a, Graph s D i a → Num s a ∧
    ∀ j b, s.mem j i → Graph s D j b → ∃ c, Succ s b c ∧ s.mem c a

def Odd (N D _ a b : M) :=
  (s.mem a N ∧ ∃ c, Graph s D a c ∧ Succ s c b) ∨ (¬ s.mem a N ∧ b = s.zero)

def Code (N D x y z : M) :=
  ∃ t g, Graph s D y t ∧ Iterates s t (Odd s N D) g ∧ Graph s g x z

def Injects (N D x : M) :=
  ∀ y u v z, s.mem y N → s.mem u N → s.mem v N → Code s N D x y z →
    Code s N D u v z → x = u ∧ y = v

def twiceQ : Relation 3 (fun {_} r v => Twice r (v 0) (v 1) (v 2)) := by reify_fo
def oddQ : Relation 5 (fun {_} r v => Odd r (v 3) (v 4) (v 0) (v 1) (v 2)) := by reify_fo

variable {s} {N D x y z u v i j a b c d k : M}

theorem doubles (h : Models s) : ∃ D, Doubles s D := by
  have step (i) (_ : Num s i) (a) : ∃! b, Twice s i a b := by
    obtain ⟨c,sc⟩ := h.adjoin a a
    obtain ⟨b,sb⟩ := h.adjoin c c
    refine ⟨b,⟨c,sc,sb⟩,?_⟩
    rintro d ⟨e,se,sd⟩
    obtain rfl := succEq h sc se
    exact succEq h sd sb
  exact iterate h s.zero twiceQ (fun _ => s.zero) step

theorem gap (h : Models s) (dbl : Doubles s D) (ni : Num s i) : Gap s D i := by
  obtain ⟨N,hn⟩ := numbers h
  obtain ⟨A,hA⟩ : ∃ A, ∀ i, s.mem i A ↔ s.mem i N ∧ Gap s D i := by separate_fo h
  have ind : Ind s A := by
    refine ⟨(hA _).mpr ⟨(hn _).mpr (numZero s),?_⟩,?_⟩
    · intro a ha
      obtain rfl := (dbl.2.2.1 a).mp ha
      exact ⟨numZero s,fun j _ e => (h.empty j e).elim⟩
    intro j hj
    obtain ⟨nj,ih⟩ := (hA _).mp hj
    have numj := (hn _).mp nj
    obtain ⟨k,sk⟩ := h.adjoin j j
    refine ⟨k,(hA _).mpr ⟨(hn _).mpr (succNum h numj sk),?_⟩,sk⟩
    intro b eb
    obtain ⟨a,ha⟩ := dbl.2.1 j numj
    have ea := (ha _).mpr rfl
    obtain ⟨c,sc,sb⟩ := (dbl.2.2.2 _ _ _ _ numj sk ea).mp eb
    obtain ⟨na,old⟩ := ih _ ea
    refine ⟨succNum h (succNum h na sc) sb,fun l d hl ed => ?_⟩
    rcases (sk _).mp hl with lj|lj
    · obtain ⟨e,se,ee⟩ := old _ _ lj ed
      exact ⟨e,se,(sb _).mpr (.inl ((sc _).mpr (.inl ee)))⟩
    · subst l
      obtain rfl := (ha _).mp ed
      exact ⟨c,sc,succMem sb⟩
  exact ((hA _).mp (ni A ind)).2

theorem double_inj (h : Models s) (dbl : Doubles s D) (ni : Num s i) (nj : Num s j)
    (ei : Graph s D i a) (ej : Graph s D j a) : i = j := by
  have bad {i j} (ni : Num s i) (ei : Graph s D i a) (ej : Graph s D j a)
      (ji : s.mem j i) : False := by
    obtain ⟨b,sb,ba⟩ := (gap h dbl ni _ ei).2 _ _ ji ej
    exact h.mem_irrefl _ ((numGood h (gap h dbl ni _ ei).1).1 _ _ ba (succMem sb))
  rcases comparable h ni nj with (eq|ij)|ji
  · exact eq
  · exact (bad nj ej ei ij).elim
  · exact (bad ni ei ej ji).elim

theorem parity (h : Models s) (dbl : Doubles s D) (ni : Num s i) (nj : Num s j)
    (ei : Graph s D i a) (ej : Graph s D j b) (sb : Succ s a b) : False := by
  rcases comparable h ni nj with (eq|ij)|ji
  · subst i
    obtain ⟨c,hc⟩ := dbl.2.1 _ nj
    have eq := ((hc _).mp ei).trans ((hc _).mp ej).symm
    exact h.mem_irrefl _ (eq ▸ succMem sb)
  · obtain ⟨c,sc,cb⟩ := (gap h dbl nj _ ej).2 _ _ ij ei
    exact h.mem_irrefl _ (succEq h sc sb ▸ cb)
  · obtain ⟨c,sc,ca⟩ := (gap h dbl ni _ ei).2 _ _ ji ej
    have tr := (numGood h (gap h dbl ni _ ei).1).1
    exact h.mem_irrefl _ (tr _ _ (tr _ _ ca (succMem sc)) (succMem sb))

theorem odd_iter (h : Models s) (onat : Ray.Omega s N) (dbl : Doubles s D) (t : M) :
    ∃ g, Iterates s t (Odd s N D) g := by
  have step (i) (_ : Num s i) (a) : ∃! b, Odd s N D i a b := by
    by_cases na : s.mem a N
    · obtain ⟨c,hc⟩ := dbl.2.1 _ ((onat _).mp na)
      obtain ⟨b,sb⟩ := h.adjoin c c
      refine ⟨b,.inl ⟨na,c,(hc _).mpr rfl,sb⟩,?_⟩
      rintro d (⟨_,e,he,sd⟩|⟨no,_⟩)
      · obtain rfl := (hc _).mp he
        exact succEq h sd sb
      · exact (no na).elim
    · exact ⟨s.zero,.inr ⟨na,rfl⟩,fun _ e => (e.resolve_left (fun l => na l.1)).2⟩
  let w : Nat → M | 3 => N | _ => D
  exact iterate h t oddQ w step

theorem code_zero (e : Code s N D s.zero y z) : Graph s D y z := by
  obtain ⟨t,g,et,it,ez⟩ := e
  exact ((it.2.2.1 _).mp ez).symm ▸ et

theorem code_num (h : Models s) (onat : Ray.Omega s N) (dbl : Doubles s D)
    (nx : Num s x) (ny : s.mem y N) (e : Code s N D x y z) : s.mem z N := by
  obtain ⟨t,g,et,it,ez⟩ := e
  obtain ⟨A,hA⟩ : ∃ A, ∀ i, s.mem i A ↔ s.mem i N ∧
      ∀ b, Graph s g i b → s.mem b N := by separate_fo h
  have ind : Ind s A := by
    refine ⟨(hA _).mpr ⟨(onat _).mpr (numZero s),?_⟩,?_⟩
    · intro b eb
      obtain rfl := (it.2.2.1 _).mp eb
      exact (onat _).mpr (gap h dbl ((onat _).mp ny) _ et).1
    intro i hi
    obtain ⟨ni,ih⟩ := (hA _).mp hi
    have numi := (onat _).mp ni
    obtain ⟨j,sj⟩ := h.adjoin i i
    refine ⟨j,(hA _).mpr ⟨(onat _).mpr (succNum h numi sj),?_⟩,sj⟩
    intro b eb
    obtain ⟨a,ha⟩ := it.2.1 i numi
    have ea := (ha _).mpr rfl
    have na := ih _ ea
    obtain ⟨_,c,ec,sb⟩ := ((it.2.2.2 _ _ _ _ numi sj ea).mp eb).resolve_right (fun e => e.1 na)
    exact (onat _).mpr (succNum h (gap h dbl ((onat _).mp na) _ ec).1 sb)
  exact ((hA _).mp (nx A ind)).2 _ ez

theorem code_succ (h : Models s) (onat : Ray.Omega s N) (dbl : Doubles s D)
    (ni : Num s i) (sj : Succ s i j) (ny : s.mem y N) (e : Code s N D j y z) :
    ∃ a c, Code s N D i y a ∧ Num s a ∧ Graph s D a c ∧ Succ s c z := by
  obtain ⟨t,g,et,it,ez⟩ := e
  obtain ⟨a,ha⟩ := it.2.1 _ ni
  have ea := (ha _).mpr rfl
  have ca : Code s N D i y a := ⟨t,g,et,it,ea⟩
  have na := code_num h onat dbl ni ny ca
  obtain ⟨_,c,ec,sz⟩ := ((it.2.2.2 _ _ _ _ ni sj ea).mp ez).resolve_right (fun e => e.1 na)
  exact ⟨a,c,ca,(onat _).mp na,ec,sz⟩

theorem injects (h : Models s) (onat : Ray.Omega s N) (dbl : Doubles s D)
    (nx : Num s x) : Injects s N D x := by
  obtain ⟨A,hA⟩ : ∃ A, ∀ x, s.mem x A ↔ s.mem x N ∧ Injects s N D x := by separate_fo h
  have ind : Ind s A := by
    refine ⟨(hA _).mpr ⟨(onat _).mpr (numZero s),?_⟩,?_⟩
    · intro y u v z ny nu nv ey ev
      rcases Ray.splitNum h ((onat _).mp nu) with rfl|⟨j,nj,su⟩
      · exact ⟨rfl,double_inj h dbl ((onat _).mp ny) ((onat _).mp nv)
          (code_zero ey) (code_zero ev)⟩
      · obtain ⟨_,_,_,nb,eb,sz⟩ := code_succ h onat dbl nj su nv ev
        exact (parity h dbl nb ((onat _).mp ny) eb (code_zero ey) sz).elim
    intro i hi
    obtain ⟨ni,ih⟩ := (hA _).mp hi
    have numi := (onat _).mp ni
    obtain ⟨k,sk⟩ := h.adjoin i i
    refine ⟨k,(hA _).mpr ⟨(onat _).mpr (succNum h numi sk),?_⟩,sk⟩
    intro y u v z ny nu nv ey ev
    obtain ⟨a,c,ca,na,ec,sc⟩ := code_succ h onat dbl numi sk ny ey
    rcases Ray.splitNum h ((onat _).mp nu) with rfl|⟨j,nj,su⟩
    · exact (parity h dbl na ((onat _).mp nv) ec (code_zero ev) sc).elim
    obtain ⟨b,d,cb,nb,ed,sd⟩ := code_succ h onat dbl nj su nv ev
    obtain rfl := succInj h sc sd
    obtain rfl := double_inj h dbl na nb ec ed
    obtain ⟨rfl,yv⟩ := ih y j v a ny ((onat _).mpr nj) nv ca cb
    exact ⟨succEq h sk su,yv⟩
  exact ((hA _).mp (nx A ind)).2

theorem build (h : Models s) (onat : Ray.Omega s N) : Pairable s N := by
  obtain ⟨D,dbl⟩ := doubles h
  obtain ⟨B,hB⟩ := TreeRec.pairBox h N N
  obtain ⟨T,hT⟩ := TreeRec.pairBox h N B
  obtain ⟨p,hp⟩ : ∃ p, ∀ w, s.mem w p ↔ s.mem w T ∧
      ∃ x y z, w = s.pair x (s.pair y z) ∧ Code s N D x y z := by separate_fo h
  obtain ⟨k,sk⟩ := h.adjoin s.zero s.zero
  refine ⟨⟨s.zero,k,(onat _).mpr (numZero s),(onat _).mpr (succNum h (numZero s) sk),
    by intro e; subst k; exact h.mem_irrefl _ (succMem sk)⟩,p,?_,?_⟩
  · intro x y nx ny
    have numx := (onat _).mp nx
    obtain ⟨t,ht⟩ := dbl.2.1 y ((onat _).mp ny)
    obtain ⟨g,it⟩ := odd_iter h onat dbl t
    obtain ⟨z,hz⟩ := it.2.1 x numx
    have e : Code s N D x y z := ⟨t,g,(ht _).mpr rfl,it,(hz _).mpr rfl⟩
    have nz := code_num h onat dbl numx ny e
    exact ⟨z,nz,(hp _).mpr ⟨hT _ _ nx (hB _ _ ny nz),x,y,z,rfl,e⟩⟩
  · have read (x y z) (e : act s p x y z) : Code s N D x y z := by
      obtain ⟨_,a,b,c,eq,code⟩ := (hp _).mp e
      obtain ⟨rfl,eq'⟩ := h.pair_inj.mp eq
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq'
      exact code
    intro x y u v z nx ny nu nv _ e f
    exact injects h onat dbl ((onat _).mp nx) y u v z ny nu nv (read _ _ _ e) (read _ _ _ f)

end ZF.Orbit.NumPair
