import ZF.RadiusPatch

/-! The map on a supported power is constructed by direct image.
The argument first works in the ordinary powerset, so it does not
assume a supported image before proving that image is supported. -/
namespace ZF.Ray
open Stage Orbit
variable {M : Type} (s : Str M)

def Travel (G W U p X A Y B f : M) :=
  ∀ x y z w F g j, s.mem x X → s.mem y Y → s.mem z X → s.mem w Y →
    Graph s f x y → Graph s f z w → Tower.Fin s W F → Tower.Sub s F U →
    Holds s G A x F → s.mem g G → s.mem j G → Square s p F g j →
    Tower.act s A g x z → Tower.act s B j y w

def Scatter (G W U p X _A Y B P C f : M) :=
  ∀ u v z w F g j, s.mem u P → s.mem z P →
    PreservesMem s X Y f u v → PreservesMem s X Y f z w →
    Tower.Fin s W F → Tower.Sub s F U → Holds s G C u F →
    s.mem g G → s.mem j G → Square s p F g j →
    Tower.act s C g u z → Tower.Carries s Y B j v w

variable {s} {N L I D' J W E G R S X Y U V U' V' A B P C Q D f g p q : M}

theorem travelBase (h : Models s) (b : Built s N L I D' J W E)
    (ag : Automorphisms s W E G R) (tx : Tail s W X)
    (d : Diagram s E p) : Travel s G W X p X R Y R p := by
  intro x y z w F g j hx _ _ _ xy zw ff _ xf hg hj sq a
  have gx := ((ag.2 _ _ _).mp a).2
  have xF := rigid h b ag _ _ ff (tx.1 _ hx)
    (fun _ hk fk => ((ag.2 _ _ _).mp (xf _ hk fk)).2)
  obtain ⟨v,r,t,xv,gr,rt,vt⟩ := sq x xF
  obtain rfl := d.eq xy xv
  obtain rfl := (((ag.1 _).mp hg).2.2.2 _ _ _ _ gx gr).1.mp rfl
  obtain rfl := d.eq zw rt
  exact (ag.2 _ _ _).mpr ⟨hj,vt⟩

theorem scatter (h : Models s) (b : Built s N L I D' J W E)
    (ag : Automorphisms s W E G R) (d : Diagram s E p)
    (bij : Tower.Bij s U V p) (ref : Reflect s U p) (tu : Tail s W U) (tv : Tail s W V)
    (nx : Tower.Next s G S X A P C) (ac : Tower.Action s G S X A)
    (bc : Tower.Action s G S Y B) (ae : Agreeing s G W P C)
    (loc : Local s G W U X A) (bf : Tower.Bij s X Y f)
    (mv : Travel s G W U p X A Y B f) :
    Scatter s G W U' p X A Y B P C f := by
  intro u v z w F g j hu hz uv zw ff _ uf hg hj sq gu y r hy hr jy
  obtain ⟨x,hx,xy⟩ := bf.2.1 _ hy
  obtain ⟨T,ft,st,xt⟩ := loc _ hx
  obtain ⟨k,hk,gk,sk⟩ := pullExtension h b ag d bij ref tu tv ff ft st hg hj sq
  obtain ⟨t,ht,kx⟩ := (ac.1 _ hk).1 _ hx
  obtain ⟨l,hl,tl⟩ := bf.1 _ ht
  have jl := mv _ _ _ _ _ _ _ hx hy ht hl xy tl ft st xt hk hj sk kx
  obtain rfl := (bc.1 _ hj).2.2.1 _ _ _ hy hr hl jy jl
  obtain ⟨z',hz',ku⟩ := Tower.image h ac nx hk hu
  obtain rfl := ae _ _ _ _ _ _ hu ff uf hg hk gk gu ku hz hz'
  have m := (Tower.transfer h nx.2 hk hu hz).mp ku _ _ hx ht kx
  exact (uv _ _ hx hy xy).symm.trans (m.trans (zw _ _ ht hr tl))

theorem Scatter.liftTravel (sc : Scatter s G W U' p X A Y B P C f)
    (h : Models s) (ny : Tower.Next s G S Y B Q D) (im : Images s X Y P Q f g) :
    Travel s G W U' p P C Q D g := by
  intro u v z w F a j hu hv hz hw uv zw ff sf uf ha hj sq au
  apply (Tower.transfer h ny.2 hj hv hw).mpr
  exact sc _ _ _ _ _ _ _ hu hz ((imageGraph h im).mp uv).2.2 ((imageGraph h im).mp zw).2.2
    ff sf uf ha hj sq au

theorem Scatter.total (sc : Scatter s G W U' p X A Y B P C f)
    (h : Models s) (ag : Automorphisms s W E G R) (ss : Tower.Supports s G W R S)
    (d : Diagram s E p) (bp : Tower.Bij s U' V' p) (tv : Tail s W V')
    (nx : Tower.Next s G S X A P C) (ny : Tower.Next s G S Y B Q D)
    (loc : Local s G W U' P C) (bf : Tower.Bij s X Y f) (im : Images s X Y P Q f g) :
    ∀ u, s.mem u P → ∃ v, s.mem v Q ∧ Graph s g u v := by
  intro u hu
  obtain ⟨F,ff,sf,uf⟩ := loc _ hu
  obtain ⟨v,hv⟩ : ∃ v, ∀ y, s.mem y v ↔ s.mem y Y ∧ ∃ x, s.mem x u ∧ Graph s f x y := by
    separate_fo h
  have uv : PreservesMem s X Y f u v := by
    intro x y hx hy xy
    refine Iff.trans ?_ (hv _).symm
    refine ⟨fun xu => ⟨hy,x,xu,xy⟩,?_⟩
    rintro ⟨_,z,zu,zy⟩
    exact (bf.2.2.2 _ _ _ (((nx.1 _).mp hu).1 _ zu) hx hy zy xy) ▸ zu
  obtain ⟨T,ft,bt⟩ := finMap h ff p (fun _ _ _ => d.eq)
  obtain ⟨Z,hZ⟩ := Tower.stabilizer h G R T
  obtain ⟨e,he,ew⟩ := identityAuto h ag
  have eu := uf e he (fun x hx => ew x (ff.1 _ hx))
  have vq : s.mem v Q := by
    refine (ny.1 _).mpr ⟨fun _ a => ((hv _).mp a).1,Z,(ss _).mpr ⟨T,ft,hZ⟩,?_⟩
    intro j hj jz
    refine sc _ _ _ _ _ _ _ hu hu uv uv ff sf uf he hj ?_ eu
    intro x hx
    obtain ⟨y,hy,xy⟩ := bp.1 _ (sf _ hx)
    have jy := ((hZ _).mp jz).2 _ (bt _ _ hx (tv.1 _ hy) xy)
    exact ⟨y,x,y,xy,ew _ (ff.1 _ hx),xy,((ag.2 _ _ _).mp jy).2⟩
  exact ⟨v,vq,(imageGraph h im).mpr ⟨hu,vq,uv⟩⟩

theorem reverseBij (bf : Tower.Bij s X Y f) (r : ∀ x y, Graph s g y x ↔ Graph s f x y) :
    Tower.Bij s Y X g := by
  refine ⟨?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,xy⟩ := bf.2.1 _ hy
    exact ⟨x,hx,(r _ _).mpr xy⟩
  · intro x hx
    obtain ⟨y,hy,xy⟩ := bf.1 _ hx
    exact ⟨y,hy,(r _ _).mpr xy⟩
  · intro y x z hy hx hz a b
    exact bf.2.2.2 _ _ _ hx hz hy ((r _ _).mp a) ((r _ _).mp b)
  · intro y w x hy hw hx a b
    exact bf.2.2.1 _ _ _ hx hy hw ((r _ _).mp a) ((r _ _).mp b)

theorem reverseImages (h : Models s) {f' g' : M} (im : Images s X Y P Q f g)
    (im' : Images s Y X Q P f' g') (rev : ∀ x y, Graph s f' y x ↔ Graph s f x y) :
    ∀ u v, Graph s g' v u ↔ Graph s g u v := by
  intro u v
  rw [imageGraph h im',imageGraph h im]
  exact ⟨fun ⟨hv,hu,k⟩ => ⟨hu,hv,fun x y hx hy xy =>
    (k _ _ hy hx ((rev _ _).mpr xy)).symm⟩,fun ⟨hu,hv,k⟩ => ⟨hv,hu,fun y x hy hx yx =>
    (k _ _ hx hy ((rev _ _).mp yx)).symm⟩⟩

theorem imagesFunctional (h : Models s) (ny : Tower.Next s G S Y B Q D)
    (bf : Tower.Bij s X Y f) (im : Images s X Y P Q f g) :
    ∀ u v w, s.mem u P → s.mem v Q → s.mem w Q → Graph s g u v → Graph s g u w → v=w := by
  intro u v w _ hv hw uv uw
  apply h.ext
  intro y
  by_cases hy : s.mem y Y
  · obtain ⟨x,hx,xy⟩ := bf.2.1 _ hy
    exact (((imageGraph h im).mp uv).2.2 _ _ hx hy xy).symm.trans
      (((imageGraph h im).mp uw).2.2 _ _ hx hy xy)
  · exact ⟨fun e => (hy (((ny.1 _).mp hv).1 _ e)).elim,
      fun e => (hy (((ny.1 _).mp hw).1 _ e)).elim⟩

end ZF.Ray
