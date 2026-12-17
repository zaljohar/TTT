import ZF.SliceBase

/-!
Section 2.2. One entire slice at once.

The new points have one common time, strictly later than the old bound
and the input slice. Their tags are their preimages. The test for x is
the set of old images of its neighbours. Choice on the power set of W
selects one admissible image of each new input. Both the tests and the
new graph are obtained by first-order Separation inside the model.
-/

namespace ZF.Ray
open Stage
variable {M : Type} {s : Str M} {N B C F S W E R f i t x y : M}

namespace Extend

def BoundedBy (s : Str M) (C F f n : M) := ∀ x y, Graph s f x y →
  (∃ i, s.mem i n ∧ AtTime s C F i x) ∧ ∃ j, s.mem j n ∧ AtTime s C F j y

theorem larger (h : Models s) {n : M} (hn : Num s n) (hi : Num s i) :
    ∃ t, Num s t ∧ s.mem n t ∧ s.mem i t := by
  rcases comparable h hn hi with e|e
  · obtain ⟨t,ht⟩ := h.adjoin i i
    exact ⟨t,succNum h hi ht,promote ht e,succMem ht⟩
  · obtain ⟨t,ht⟩ := h.adjoin n n
    exact ⟨t,succNum h hn ht,succMem ht,(ht i).mpr (.inl e)⟩

theorem enlarge (h : Models s) {n : M} (ht : Num s t) (e : s.mem n t)
    (hf : BoundedBy s C F f n) : BoundedBy s C F f t := by
  intro x y hxy
  obtain ⟨⟨i,hi,hx⟩,j,hj,hy⟩ := hf _ _ hxy
  have tr := (numGood h ht).1
  exact ⟨⟨i,tr _ _ e hi,hx⟩,j,tr _ _ e hj,hy⟩

theorem may_touch (h : Models s) (he : Edges s W E) {a b : M}
    (hx : Col s x a) (hy : Col s y b) (e : Edge s E x y) : Allow s a b := by
  obtain ⟨i,d,A,rfl⟩ := hx
  obtain ⟨j,u,V,rfl⟩ := hy
  rcases ((edges_iff h he _ _).mp e).2.2 with l|l
  · exact ((later_iff h).mp l).2.1
  · obtain ⟨r,p,q,hb,ha,hpq⟩ := ((later_iff h).mp l).2.1
    exact ⟨r,q,p,ha,hb,hpq.symm⟩

def Candidate (s : Str M) (C F W E R f t x y : M) :=
  s.mem y W ∧ Relates s R x y ∧ AtTime s C F t y ∧
  (∃ d A, y = Point s t d x A) ∧
  ∀ u v, Graph s f u v → (Edge s E x u ↔ Edge s E y v)

theorem candidate (h : Models s) (built : Built s N B C F S W E)
    (compat : Compatible s R) (iso : BoundedIso s C F W E R f)
    (ht : Num s t) (hb : BoundedBy s C F f t)
    (it : s.mem i t) (hx : AtTime s C F i x) (elig : Eligible s C R x) :
    ∃ y, Candidate s C F W E R f t x y := by
  obtain ⟨hn,_,_,hF,_,hw,he,addr⟩ := built
  obtain ⟨a,b,hxa,hbC,hab⟩ := elig
  obtain ⟨D,hD⟩ := getAddr hF ht
  have earlier := addr t D ((hn _).mpr ht) hD
  have xd := (earlier x).mpr (.inr ⟨i,it,hx⟩)
  obtain ⟨A,hA⟩ : ∃ A, ∀ v, s.mem v A ↔ s.mem v D ∧
      ∃ u, Graph s f u v ∧ Edge s E x u := by separate_fo h
  have vy : AtTime s C F t (Point s t b x A) :=
    ⟨D,hD,b,x,A,hbC,xd,fun v e => ((hA _).mp e).1,rfl⟩
  have wy := (hw _).mpr ⟨t,(hn _).mpr ht,vy⟩
  refine ⟨_,wy,⟨a,b,hxa,⟨t,x,A,rfl⟩,hab⟩,vy,⟨b,A,rfl⟩,?_⟩
  intro u v huv
  obtain ⟨_,wv,c,d,huc,hvd,hcd⟩ := iso.entry h huv
  obtain ⟨j,hjt,vt⟩ := (hb u v huv).2
  have vd := (earlier v).mpr (.inr ⟨j,hjt,vt⟩)
  obtain ⟨k,r,L,rfl⟩ := hvd
  have eq := point_time h (i := k) (c := d) (b := r) (A := L) rfl vt
  subst k
  rw [edge_earlier h he wy wv ht hjt,hA]
  constructor
  · intro hxu
    exact ⟨(compat a b c d hab hcd).mp (may_touch h he hxa huc hxu),vd,u,huv,hxu⟩
  · rintro ⟨_,_,z,hz,hxz⟩
    have eq := (iso.2.1 _ _ _ _ hz huv).1.mpr rfl
    exact eq ▸ hxz

def New (s : Str M) (C F R f i x : M) :=
  AtTime s C F i x ∧ Eligible s C R x ∧ ¬ ∃ y, Graph s f x y

def Selection (s : Str M) (C F W E R f t i u x y : M) :=
  New s C F R f i x ∧ ∃ A, (∀ z, s.mem z A ↔ Candidate s C F W E R f t x z) ∧
    Graph s u A y

def Selector (s : Str M) (W u : M) :=
  ∀ A, Sub s A W → (∃ z, s.mem z A) →
    ∃ y, s.mem y A ∧ ∀ z, Graph s u A z ↔ z = y

theorem getSelector (h : Models s) (W : M) : ∃ u, Selector s W u := by
  obtain ⟨P,hP⟩ := h.power W
  obtain ⟨u,hu⟩ := h.choice P
  exact ⟨u,fun A ha => hu A ((hP A).mpr ha)⟩

theorem pick (h : Models s) {u : M} (hu : Selector s W u)
    (hn : New s C F R f i x) (ex : ∃ y, Candidate s C F W E R f t x y) :
    ∃ y, Candidate s C F W E R f t x y ∧
      ∀ z, Selection s C F W E R f t i u x z ↔ z = y := by
  obtain ⟨A,hA⟩ : ∃ A, ∀ z, s.mem z A ↔ s.mem z W ∧
      Candidate s C F W E R f t x z := by separate_fo h
  have hx (z) : s.mem z A ↔ Candidate s C F W E R f t x z :=
    (hA z).trans ⟨And.right,fun hz => ⟨hz.1,hz⟩⟩
  obtain ⟨z,hz⟩ := ex
  obtain ⟨y,hy,eq⟩ := hu A (fun w hw => ((hx w).mp hw).1) ⟨z,(hx _).mpr hz⟩
  refine ⟨y,(hx _).mp hy,?_⟩
  intro w
  constructor
  · rintro ⟨_,L,hL,g⟩
    have le : L = A := h.ext (fun a => (hL _).trans (hx _).symm)
    exact (eq w).mp (le ▸ g)
  · rintro rfl
    exact ⟨hn,A,hx,(eq _).mpr rfl⟩

theorem no_link (h : Models s) (he : Edges s W E)
    (hx : AtTime s C F i x) (hy : AtTime s C F i y) : ¬ Edge s E x y := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := hx
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := hy
  exact edge_same h he

theorem mixed (h : Models s) (hb : BoundedBy s C F f t) (nx : New s C F R f i x)
    (cy : Candidate s C F W E R f t x y) {a b : M} (hab : Graph s f a b) :
    (x = a ↔ y = b) ∧ (Edge s E x a ↔ Edge s E y b) := by
  refine ⟨⟨?_,?_⟩,cy.2.2.2.2 _ _ hab⟩
  · rintro rfl
    exact (nx.2.2 ⟨_,hab⟩).elim
  · rintro rfl
    obtain ⟨d,A,e⟩ := cy.2.2.2.1
    obtain ⟨j,hj,hb'⟩ := (hb _ _ hab).2
    have eq := point_time h e hb'
    subst j
    exact (h.mem_irrefl _ hj).elim

theorem step (h : Models s) (built : Built s N B C F S W E)
    (compat : Compatible s R) (iso : BoundedIso s C F W E R f)
    (hi : Num s i) (ht : Num s t) (hb : BoundedBy s C F f t) (it : s.mem i t) :
    ∃ g, BoundedIso s C F W E R g ∧ Sub s f g ∧
      ∀ x, AtTime s C F i x → Eligible s C R x → ∃ y, Graph s g x y := by
  have he := built.2.2.2.2.2.2.1
  have wx : ∀ x, AtTime s C F i x → s.mem x W := fun x hx =>
    (built.2.2.2.2.2.1 x).mpr ⟨i,(built.1 _).mpr hi,hx⟩
  obtain ⟨u,hu⟩ := getSelector h W
  have select (a : M) (ha : New s C F R f i a) :
      ∃ y, Candidate s C F W E R f t a y ∧
        ∀ z, Selection s C F W E R f t i u a z ↔ z = y :=
    pick h hu ha (candidate h built compat iso ht hb it ha.1 ha.2.1)
  have chosen {a b : M} (hab : Selection s C F W E R f t i u a b) :
      Candidate s C F W E R f t a b := by
    obtain ⟨y,hy,eq⟩ := select a hab.1
    rwa [(eq b).mp hab]
  obtain ⟨P,hP⟩ := TreeRec.pairBox h W W
  obtain ⟨L,hL⟩ : ∃ L, ∀ z, s.mem z L ↔ s.mem z P ∧
      ∃ a b, z = s.pair a b ∧ Selection s C F W E R f t i u a b := by separate_fo h
  obtain ⟨g,hg⟩ := h.binUnion f L
  have val (a b) : Graph s g a b ↔ Graph s f a b ∨ Selection s C F W E R f t i u a b := by
    rw [Graph,hg,hL]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨_,a',b',e,v⟩
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
      exact v
    · exact fun v => ⟨hP a b (wx a v.1.1) (chosen v).1,a,b,rfl,v⟩
  refine ⟨g,⟨?_,?_,?_⟩,fun z hz => (hg z).mpr (.inl hz),?_⟩
  · intro z hz
    rcases (hg z).mp hz with hf|hl
    · exact iso.1 z hf
    · obtain ⟨_,a,b,rfl,v⟩ := (hL z).mp hl
      exact ⟨a,b,rfl,wx a v.1.1,(chosen v).1,(chosen v).2.1⟩
  · intro a b p q ab pq
    rcases (val _ _).mp ab with f₁|v₁ <;> rcases (val _ _).mp pq with f₂|v₂
    · exact iso.2.1 _ _ _ _ f₁ f₂
    · obtain ⟨e,l⟩ := mixed h hb v₂.1 (chosen v₂) f₁
      exact ⟨⟨fun a => (e.mp a.symm).symm,fun b => (e.mpr b.symm).symm⟩,
        ⟨fun a => edge_symm h he (l.mp (edge_symm h he a)),
         fun b => edge_symm h he (l.mpr (edge_symm h he b))⟩⟩
    · exact mixed h hb v₁.1 (chosen v₁) f₂
    · have c₁ := chosen v₁
      have c₂ := chosen v₂
      have n₁ := no_link h he v₁.1.1 v₂.1.1
      have n₂ := no_link h he c₁.2.2.1 c₂.2.2.1
      refine ⟨⟨?_,?_⟩,⟨fun e => (n₁ e).elim,fun e => (n₂ e).elim⟩⟩
      · rintro rfl
        obtain ⟨w,_,eq⟩ := select a v₁.1
        exact ((eq b).mp v₁).trans ((eq q).mp v₂).symm
      · intro e
        obtain ⟨d,A,e₁⟩ := c₁.2.2.2.1
        obtain ⟨k,B,e₂⟩ := c₂.2.2.2.1
        exact ((point_inj h).mp (e₁.symm.trans (e.trans e₂))).2.2.1
  · obtain ⟨n,hn⟩ := h.adjoin t t
    have nt := succMem (s:=s) (n:=t) (k:=n) hn
    have nn := succNum h ht hn
    refine ⟨n,nn,?_⟩
    intro a b ab
    rcases (val _ _).mp ab with f₁|v₁
    · exact enlarge h nn nt hb _ _ f₁
    · exact ⟨⟨i,(hn _).mpr (.inl it),v₁.1.1⟩,t,nt,(chosen v₁).2.2.1⟩
  · intro a ha el
    by_cases old : ∃ b, Graph s f a b
    · obtain ⟨b,ab⟩ := old
      exact ⟨b,(val a b).mpr (.inl ab)⟩
    · obtain ⟨b,_,eq⟩ := select a ⟨ha,el,old⟩
      exact ⟨b,(val a b).mpr (.inr ((eq b).mpr rfl))⟩

end Extend

/-- Simultaneously adjoin all as yet unmatched eligible vertices of a
    given time. The new time bound and the entire extension are internal. -/
theorem extend_left (h : Models s) (built : Built s N B C F S W E)
    (compat : Compatible s R) (iso : BoundedIso s C F W E R f) (hi : Num s i) :
    ∃ g, BoundedIso s C F W E R g ∧ Sub s f g ∧
      ∀ x, AtTime s C F i x → Eligible s C R x → ∃ y, Graph s g x y := by
  obtain ⟨n,hn,hb⟩ := iso.2.2
  obtain ⟨t,ht,nt,it⟩ := Extend.larger h hn hi
  exact Extend.step h built compat iso hi ht (Extend.enlarge h ht nt hb) it

end ZF.Ray
