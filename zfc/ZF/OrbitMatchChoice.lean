import ZF.OrbitMatchFamilies

/-!
Given a bijection on orbit sets, the existence of one suitable pair of
points per matched orbit pair suffices. Their selection, the extraction of
transversals and the final graph of the pointwise map all take place inside
the first-order structure.
-/
namespace ZF.Orbit
open Tower Stage
variable {M : Type} {s : Str M} {G X A Y B D E p K : M}

theorem select_reps (h : Models s) (dx : Partition s G X A D)
    (dy : Partition s G Y B E) (mp : Correspond s G A B D E p)
    (picked : OnPairs s G A B D E p K) :
    ∃ R S q, Matched s G X A Y B R S q := by
  obtain ⟨R,hR⟩ : ∃ R, ∀ x, s.mem x R ↔ s.mem x X ∧
      ∃ U V y, Pick s G A B D E p K U V x y := by separate_fo h
  obtain ⟨S,hS⟩ : ∃ S, ∀ y, s.mem y S ↔ s.mem y Y ∧
      ∃ U V x, Pick s G A B D E p K U V x y := by separate_fo h
  obtain ⟨C,hC⟩ := TreeRec.pairBox h X Y
  obtain ⟨q,hq⟩ : ∃ q, ∀ z, s.mem z q ↔ s.mem z C ∧
      ∃ U V x y, z = s.pair x y ∧ Pick s G A B D E p K U V x y := by separate_fo h
  have sel {U V x y : M} (hp : Pick s G A B D E p K U V x y) :
      s.mem x R ∧ s.mem y S ∧ Graph s q x y := by
    obtain ⟨hx,hy,_⟩ := picked.2.1 _ _ _ _ hp
    have xx := dx.1 _ hp.1 _ hx
    have yy := dy.1 _ hp.2.1 _ hy
    exact ⟨(hR _).mpr ⟨xx,U,V,y,hp⟩,(hS _).mpr ⟨yy,U,V,x,hp⟩,
      (hq _).mpr ⟨hC _ _ xx yy,U,V,x,y,rfl,hp⟩⟩
  have view {x y : M} (xy : Graph s q x y) : ∃ U V, Pick s G A B D E p K U V x y := by
    obtain ⟨_,U,V,x',y',e,hp⟩ := (hq _).mp xy
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact ⟨U,V,hp⟩
  have uniqLeft {U V U' V' x y x' y' : M}
      (hp : Pick s G A B D E p K U V x y) (hp' : Pick s G A B D E p K U' V' x' y')
      (eu : U = U') : x = x' ∧ y = y' := by
    subst U'
    have eqv := mp.1.2.2.1 _ _ _ hp.1 hp.2.1 hp'.2.1 hp.2.2.1 hp'.2.2.1
    subst V'
    exact picked.2.2 _ _ _ _ _ _ hp hp'
  have uniqRight {U V U' V' x y x' y' : M}
      (hp : Pick s G A B D E p K U V x y) (hp' : Pick s G A B D E p K U' V' x' y')
      (ev : V = V') : x = x' ∧ y = y' := by
    subst V'
    exact uniqLeft hp hp' (mp.1.2.2.2 _ _ _ hp.1 hp'.1 hp.2.1 hp.2.2.1 hp'.2.2.1)
  refine ⟨R,S,q,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_⟩
  · exact fun x hx => ((hR x).mp hx).1
  · intro x hx
    obtain ⟨U,du,xu⟩ := dx.2.1 _ hx
    obtain ⟨V,ev,uv⟩ := mp.1.1 _ du
    obtain ⟨r,y,hp⟩ := picked.1 _ _ du ev uv
    obtain ⟨g,hg,gr⟩ := dx.2.2.1 _ _ _ du (picked.2.1 _ _ _ _ hp).1 xu
    exact ⟨r,g,(sel hp).1,hg,gr⟩
  · intro r r' g hr hr' hg gr
    obtain ⟨_,U,V,y,hp⟩ := (hR r).mp hr
    obtain ⟨_,U',V',y',hp'⟩ := (hR r').mp hr'
    have eq := dx.2.2.2 _ _ _ _ _ hp.1 hp'.1
      (picked.2.1 _ _ _ _ hp).1 (picked.2.1 _ _ _ _ hp').1 hg gr
    exact (uniqLeft hp hp' eq).1
  · exact fun y hy => ((hS y).mp hy).1
  · intro y hy
    obtain ⟨V,ev,yv⟩ := dy.2.1 _ hy
    obtain ⟨U,du,uv⟩ := mp.1.2.1 _ ev
    obtain ⟨x,q,hp⟩ := picked.1 _ _ du ev uv
    obtain ⟨g,hg,gq⟩ := dy.2.2.1 _ _ _ ev (picked.2.1 _ _ _ _ hp).2.1 yv
    exact ⟨q,g,(sel hp).2.1,hg,gq⟩
  · intro r r' g hr hr' hg gr
    obtain ⟨_,U,V,x,hp⟩ := (hS r).mp hr
    obtain ⟨_,U',V',x',hp'⟩ := (hS r').mp hr'
    have eq := dy.2.2.2 _ _ _ _ _ hp.2.1 hp'.2.1
      (picked.2.1 _ _ _ _ hp).2.1 (picked.2.1 _ _ _ _ hp').2.1 hg gr
    exact (uniqRight hp hp' eq).2
  · intro x hx
    obtain ⟨_,U,V,y,hp⟩ := (hR x).mp hx
    exact ⟨y,(sel hp).2⟩
  · intro y hy
    obtain ⟨_,U,V,x,hp⟩ := (hS y).mp hy
    exact ⟨x,(sel hp).1,(sel hp).2.2⟩
  · intro x y w _ _ _ xy xw
    obtain ⟨U,V,hp⟩ := view xy
    obtain ⟨U',V',hp'⟩ := view xw
    have xu := (picked.2.1 _ _ _ _ hp).1
    obtain ⟨g,hg,gx⟩ := dx.2.2.1 _ _ _ hp.1 xu xu
    have eq := dx.2.2.2 _ _ _ _ _ hp.1 hp'.1 xu (picked.2.1 _ _ _ _ hp').1 hg gx
    exact (uniqLeft hp hp' eq).2
  · intro x z y _ _ _ xy zy
    obtain ⟨U,V,hp⟩ := view xy
    obtain ⟨U',V',hp'⟩ := view zy
    have yv := (picked.2.1 _ _ _ _ hp).2.1
    obtain ⟨g,hg,gy⟩ := dy.2.2.1 _ _ _ hp.2.1 yv yv
    have eq := dy.2.2.2 _ _ _ _ _ hp.2.1 hp'.2.1 yv (picked.2.1 _ _ _ _ hp').2.1 hg gy
    exact (uniqRight hp hp' eq).1
  · intro x y _ _ xy
    obtain ⟨U,V,hp⟩ := view xy
    exact (picked.2.1 _ _ _ _ hp).2.2

theorem assemble_classes (h : Models s) (laws : Synchronous s G X A Y B)
    (ng : ∃ g, s.mem g G) (dx : Classes s G X A D) (dy : Classes s G Y B E)
    (mp : Correspond s G A B D E p) : ∃ f, Isomorphism s G X A Y B f := by
  have px := partition h laws ng dx
  have py := partition h laws.flip ng dy
  obtain ⟨K,hK⟩ := choose h px py mp
  obtain ⟨R,S,q,hm⟩ := select_reps h px py mp hK
  exact assemble h laws hm

def classPrinciple (s : Str M) : Prop :=
  ∀ G X A Y B, Synchronous s G X A Y B → (∃ g, s.mem g G) →
    ∃ D E, Classes s G X A D ∧ Classes s G Y B E ∧
      ((∃ p, Correspond s G A B D E p) → ∃ f, Isomorphism s G X A Y B f)

def classSentence : Sentence classPrinciple := by reify_fo

theorem classClosed : (purify classSentence.form).Closed := by
  apply purify_closed
  check_fo_closed

theorem pure_class_matching : Proves PureZFC (purify classSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro U _ r h v
  apply (classSentence.correct r v).mpr
  intro G X A Y B laws ng
  obtain ⟨D,dx⟩ := classes h G X A
  obtain ⟨E,dy⟩ := classes h G Y B
  exact ⟨D,E,dx,dy,fun ⟨p,mp⟩ => assemble_classes h laws ng dx dy mp⟩

end ZF.Orbit
