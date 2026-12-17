import ZF.TowerLift

/-! The sequence of all successive direct images, indexed by internal ω. -/
namespace ZF.Orbit
open Stage Tower
variable {M : Type} (s : Str M)

def ImageStep (F H i p q : M) := ∃ j X A Y B P C Q D,
  Succ s i j ∧ value s F i X A ∧ value s H i Y B ∧
  value s F j P C ∧ value s H j Q D ∧ Images s X Y P Q p q

def imageStepQ : Relation 5 (fun {_} t v => ImageStep t (v 3) (v 4) (v 0) (v 1) (v 2)) :=
  by reify_fo

def AtRank (G F H K i : M) := ∃ X A Y B p, value s F i X A ∧ value s H i Y B ∧
  Graph s K i p ∧ Isomorphism s G X A Y B p

def AllLifts (G F H f K : M) :=
  Iterates s f (ImageStep s F H) K ∧ (∀ i, Num s i → AtRank s G F H K i) ∧
  ∀ i j X A Y B P C Q D p q, Num s i → Succ s i j → value s F i X A → value s H i Y B →
    value s F j P C → value s H j Q D → Graph s K i p → Graph s K j q →
    Lifted s G X Y P C Q D p q

def LiftsSpec := ∀ G S U R V T F H f,
  Sequence s G S U R F → Sequence s G S V T H →
  Isomorphism s G U R V T f → ∃ K, AllLifts s G F H f K

variable {s} {G S U R V T F H f K i j X A Y B P C Q D p q : M}

lemma eqValue (h : Models s) (sf : Sequence s G S U R F) (ni : Num s i)
    (vx : value s F i X A) (vy : value s F i Y B) : X = Y ∧ A = B := by
  obtain ⟨u,hu⟩ := sf.1.2.1 _ ni
  exact h.pair_inj.mp (((hu _).mp vx).trans ((hu _).mp vy).symm)

lemma stepIff (h : Models s) (sf : Sequence s G S U R F) (sh : Sequence s G S V T H)
    (ni : Num s i) (sj : Succ s i j) (vx : value s F i X A) (vy : value s H i Y B)
    (vp : value s F j P C) (vq : value s H j Q D) :
    ImageStep s F H i p q ↔ Images s X Y P Q p q := by
  refine ⟨?_,fun a => ⟨j,X,A,Y,B,P,C,Q,D,sj,vx,vy,vp,vq,a⟩⟩
  rintro ⟨k,_,_,_,_,_,_,_,_,sk,x,y,u,v,a⟩
  obtain rfl := succEq h sj sk
  obtain ⟨rfl,rfl⟩ := eqValue h sf ni vx x
  obtain ⟨rfl,rfl⟩ := eqValue h sh ni vy y
  obtain ⟨rfl,rfl⟩ := eqValue h sf (succNum h ni sj) vp u
  obtain ⟨rfl,rfl⟩ := eqValue h sh (succNum h ni sj) vq v
  exact a

lemma stepExists (h : Models s) (sf : Sequence s G S U R F) (sh : Sequence s G S V T H)
    (i : M) (ni : Num s i) (p : M) : ∃! q, ImageStep s F H i p q := by
  obtain ⟨j,sj⟩ := h.adjoin i i
  obtain ⟨X,A,vx,_⟩ := sf.2.1 _ ni
  obtain ⟨Y,B,vy,_⟩ := sh.2.1 _ ni
  obtain ⟨P,C,vp,_⟩ := sf.2.1 _ (succNum h ni sj)
  obtain ⟨Q,D,vq,_⟩ := sh.2.1 _ (succNum h ni sj)
  obtain ⟨q,a,u⟩ := imagesExist h X Y P Q p
  exact ⟨q,(stepIff h sf sh ni sj vx vy vp vq).mpr a,
    fun _ b => u _ ((stepIff h sf sh ni sj vx vy vp vq).mp b)⟩

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

lemma ranksIso (h : Models s) (sf : Sequence s G S U R F) (sh : Sequence s G S V T H)
    (a : Isomorphism s G U R V T f) (it : Iterates s f (ImageStep s F H) K) :
    ∀ i, Num s i → AtRank s G F H K i := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ i, s.mem i Z ↔ s.mem i N ∧ AtRank s G F H K i := by separate_fo h
  have ind : Ind s Z := by
    refine ⟨(hZ _).mpr ⟨(hN _).mpr (numZero s),U,R,V,T,f,(sf.1.2.2.1 _).mpr rfl,
      (sh.1.2.2.1 _).mpr rfl,(it.2.2.1 _).mpr rfl,a⟩,?_⟩
    intro i hi
    obtain ⟨hin,X,A,Y,B,p,vx,vy,gp,iso⟩ := (hZ _).mp hi
    have ni := (hN _).mp hin
    obtain ⟨j,sj⟩ := h.adjoin i i
    have nj := succNum h ni sj
    obtain ⟨P,C,vp,_⟩ := sf.2.1 _ nj
    obtain ⟨Q,D,vq,_⟩ := sh.2.1 _ nj
    obtain ⟨q,hq⟩ := it.2.1 _ nj
    have gq := (hq q).mpr rfl
    have im := (stepIff h sf sh ni sj vx vy vp vq).mp ((it.2.2.2 _ _ _ _ ni sj gp).mp gq)
    have lu := lifted h (succession h sf.1 ni sj vx vp) (succession h sh.1 ni sj vy vq) iso im
    exact ⟨j,(hZ _).mpr ⟨(hN _).mpr nj,P,C,Q,D,q,vp,vq,gq,lu.1⟩,sj⟩
  exact fun _ ni => ((hZ _).mp (ni _ ind)).2

theorem lifts (h : Models s) : LiftsSpec s := by
  intro G S U R V T F H f sf sh iso
  let v : Nat → M := fun i => if i = 3 then F else H
  obtain ⟨K,it⟩ : ∃ K, Iterates s f (ImageStep s F H) K := by
    exact iterate h f imageStepQ v (stepExists h sf sh)
  have ri := ranksIso h sf sh iso it
  refine ⟨K,it,ri,?_⟩
  intro i j X A Y B P C Q D p q ni sj vx vy vp vq gp gq
  obtain ⟨_,_,_,_,r,x,y,gr,a⟩ := ri _ ni
  obtain ⟨rfl,rfl⟩ := eqValue h sf ni vx x
  obtain ⟨rfl,rfl⟩ := eqValue h sh ni vy y
  obtain ⟨w,hw⟩ := it.2.1 i ni
  have e := ((hw _).mp gp).trans ((hw _).mp gr).symm
  subst r
  have im := (stepIff h sf sh ni sj vx vy vp vq).mp ((it.2.2.2 _ _ _ _ ni sj gp).mp gq)
  exact lifted h (succession h sf.1 ni sj vx vp) (succession h sh.1 ni sj vy vq) a im

def liftsSentence : Sentence LiftsSpec := by reify_fo

theorem liftsClosed : (purify liftsSentence.form).Closed := by
  apply purify_closed
  check_fo_closed

theorem pure_lifts : Proves PureZFC (purify liftsSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro U _ r h v
  exact (liftsSentence.correct r v).mpr (lifts h)

end ZF.Orbit
