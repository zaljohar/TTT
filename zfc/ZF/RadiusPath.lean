import ZF.RadiusShared

/-!
# Transport through an arbitrary internal rank

The two graphs of direct images are built on the whole internal ω by
Replacement. Bijection and local commutation are asserted through the
last valid radius only. Reflection of colours is required strictly
before that radius.
-/
namespace ZF.Ray
open Stage Orbit
variable {M : Type} (s : Str M)

def Matches (H K p q n : M) := ∀ i U V, Up s n i → Graph s H i U → Graph s K i V →
  Tower.Bij s U V p ∧ (s.mem i n → Reflect s U p ∧ Reflect s V q)

def PairTravel (G W U V p q X A Y B f g : M) :=
  Tower.Bij s X Y f ∧ (∀ x y, Graph s g y x ↔ Graph s f x y) ∧
  Travel s G W U p X A Y B f ∧ Travel s G W V q Y B X A g

def LevelTravel (G W H K p q F T J R i : M) :=
  ∃ U V X A Y B f g, Graph s H i U ∧ Graph s K i V ∧
    Tower.value s F i X A ∧ Tower.value s T i Y B ∧ Graph s J i f ∧ Graph s R i g ∧
    PairTravel s G W U V p q X A Y B f g

def Path (G W H K p q F T J R n : M) :=
  Iterates s p (ImageStep s F T) J ∧ Iterates s q (ImageStep s T F) R ∧
  ∀ i, Num s i → Up s n i → LevelTravel s G W H K p q F T J R i

variable {s} {N L I O M' W E G Z S X₀ Y₀ H K p q F T J R n i j U V U' V'
  X A Y B P C Q D f g f' g' : M}

theorem pairStep (h : Models s) (b : Built s N L I O M' W E)
    (ag : Automorphisms s W E G Z) (ss : Tower.Supports s G W Z S)
    (d : Diagram s E p) (rv : Reverse s p q)
    (tu : Tail s W U) (tv : Tail s W V) (tu' : Tail s W U') (tv' : Tail s W V')
    (bp : Tower.Bij s U V p) (bp' : Tower.Bij s U' V' p)
    (rp : Reflect s U p) (rq : Reflect s V q)
    (nx : Tower.Next s G S X A P C) (ny : Tower.Next s G S Y B Q D)
    (ac : Tower.Action s G S X A) (bc : Tower.Action s G S Y B)
    (ep : Agreeing s G W P C) (eq : Agreeing s G W Q D)
    (lx : Local s G W U X A) (ly : Local s G W V Y B)
    (lp : Local s G W U' P C) (lq : Local s G W V' Q D)
    (tr : PairTravel s G W U V p q X A Y B f g)
    (im : Images s X Y P Q f f') (in' : Images s Y X Q P g g') :
    PairTravel s G W U' V' p q P C Q D f' g' := by
  obtain ⟨bf,rev,mf,mg⟩ := tr
  have bg := reverseBij bf rev
  have sc := scatter (U':=U') h b ag d bp rp tu tv nx ac bc ep lx bf mf
  have sd := scatter (U':=V') h b ag (d.rev rv) (reverseBij bp rv.2) rq tv tu ny bc ac eq ly bg mg
  have rt := reverseImages h im in' rev
  refine ⟨⟨sc.total h ag ss d bp' tv' nx ny lp bf im,?_,imagesFunctional h ny bf im,?_⟩,
    rt,sc.liftTravel h ny im,sd.liftTravel h nx in'⟩
  · intro v hv
    obtain ⟨u,hu,vu⟩ := sd.total h ag ss (d.rev rv) (reverseBij bp' rv.2) tu' ny nx lq bg in' v hv
    exact ⟨u,hu,(rt _ _).mp vu⟩
  · intro u w v hu hw hv uv wv
    exact imagesFunctional h nx bg in' _ _ _ hv hu hw ((rt _ _).mpr uv) ((rt _ _).mpr wv)

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem path (h : Models s) (b : Built s N L I O M' W E)
    (ag : Automorphisms s W E G Z) (ss : Tower.Supports s G W Z S)
    (tx : Tail s W X₀) (ty : Tail s W Y₀) (a : Balls s W X₀ H) (c : Balls s W Y₀ K)
    (sf : Tower.Sequence s G S X₀ Z F) (st : Tower.Sequence s G S Y₀ Z T)
    (d : Diagram s E p) (rv : Reverse s p q) (nn : Num s n) (mt : Matches s H K p q n) :
    ∃ J R, Path s G W H K p q F T J R n := by
  obtain ⟨J,it⟩ : ∃ J, Iterates s p (ImageStep s F T) J :=
    iterate h p imageStepQ (fun i => if i = 3 then F else T) (stepExists h sf st)
  obtain ⟨R,ir⟩ : ∃ R, Iterates s q (ImageStep s T F) R :=
    iterate h q imageStepQ (fun i => if i = 3 then T else F) (stepExists h st sf)
  obtain ⟨Z',hz⟩ : ∃ Z', ∀ i, s.mem i Z' ↔ s.mem i N ∧
      (Up s n i → LevelTravel s G W H K p q F T J R i) := by separate_fo h
  have ind : Ind s Z' := by
    refine ⟨(hz _).mpr ⟨(b.omega _).mpr (numZero s),?_⟩,?_⟩
    · intro up
      have gx := (a.2.2.1 X₀).mpr rfl
      have gy := (c.2.2.1 Y₀).mpr rfl
      exact ⟨X₀,Y₀,X₀,Z,Y₀,Z,p,q,gx,gy,(sf.1.2.2.1 _).mpr rfl,(st.1.2.2.1 _).mpr rfl,
        (it.2.2.1 _).mpr rfl,(ir.2.2.1 _).mpr rfl,(mt _ _ _ up gx gy).1,rv.2,
        travelBase h b ag tx d,travelBase h b ag ty (d.rev rv)⟩
    · intro i hi
      obtain ⟨im,ih⟩ := (hz _).mp hi
      have ni := (b.omega _).mp im
      obtain ⟨j,sj⟩ := h.adjoin i i
      have nj := succNum h ni sj
      refine ⟨j,(hz _).mpr ⟨(b.omega _).mpr nj,?_⟩,sj⟩
      intro uj
      have li := strip (numGood h nn).1 uj (succMem sj)
      obtain ⟨U,V,X,A,Y,B,f,g,hu,hv,vx,vy,gf,gg,tr⟩ := ih (.inr li)
      obtain ⟨U',hU⟩ := a.2.1 _ nj
      obtain ⟨V',hV⟩ := c.2.1 _ nj
      obtain ⟨P,C,vp,_⟩ := sf.2.1 _ nj
      obtain ⟨Q,D,vq,_⟩ := st.2.1 _ nj
      obtain ⟨f',hf⟩ := it.2.1 _ nj
      obtain ⟨g',hg⟩ := ir.2.1 _ nj
      have hu' := (hU _).mpr rfl
      have hv' := (hV _).mpr rfl
      have gf' := (hf _).mpr rfl
      have gg' := (hg _).mpr rfl
      have im' := (stepIff h sf st ni sj vx vy vp vq).mp ((it.2.2.2 _ _ _ _ ni sj gf).mp gf')
      have in' := (stepIff h st sf ni sj vy vx vq vp).mp ((ir.2.2.2 _ _ _ _ ni sj gg).mp gg')
      obtain ⟨bp,rp⟩ := mt _ _ _ (.inr li) hu hv
      refine ⟨U',V',P,C,Q,D,f',g',hu',hv',vp,vq,gf',gg',?_⟩
      exact pairStep h b ag ss d rv (a.tail h b tx ni hu) (c.tail h b ty ni hv)
        (a.tail h b tx nj hu') (c.tail h b ty nj hv') bp (mt _ _ _ uj hu' hv').1
        (rp li).1 (rp li).2 (Tower.succession h sf.1 ni sj vx vp)
        (Tower.succession h st.1 ni sj vy vq) (rankFacts h ss tx sf ni vx).1
        (rankFacts h ss ty st ni vy).1 (agreeing h ag tx sf nj vp) (agreeing h ag ty st nj vq)
        (localize h b ag ss tx sf a ni hu vx) (localize h b ag ss ty st c ni hv vy)
        (localize h b ag ss tx sf a nj hu' vp) (localize h b ag ss ty st c nj hv' vq) tr im' in'
  exact ⟨J,R,it,ir,fun _ ni => ((hz _).mp (ni _ ind)).2⟩

end ZF.Ray
