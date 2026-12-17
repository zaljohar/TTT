import ZF.CountIso

/-! The orbits which meet the fixed-point set of F form a part of the
cover. Their collection depends only on the diagram of F. -/
namespace ZF.Orbit
open Stage Tower Ray
variable {M : Type} (s : Str M)

def SliceOf (G Z B O F T : M) :=
  ∀ R, s.mem R T ↔ s.mem R O ∧ ∃ x, s.mem x R ∧ s.mem x Z ∧ Holds s G B x F

def Slices (G W U Z B O I : M) :=
  ∀ T, s.mem T I ↔ ∃ F, Tower.Fin s W F ∧ Tower.Sub s F U ∧ SliceOf s G Z B O F T

variable {s} {N L C D J W E G A S Z B O U F T R K P f g V I x y : M}

theorem move_holds (h : Models s) (ag : Automorphisms s W E G A)
    (iv : Inherited s G W A Z B) (ea : Agreeing s G W Z B)
    (ff : Tower.Fin s W F) (hg : s.mem g G)
    (mt : ∀ x, s.mem x F → ∃ y, s.mem y T ∧ Graph s g x y)
    (hx : s.mem x Z) (hy : s.mem y Z) (xy : act s B g x y)
    (fx : Holds s G B x F) : Holds s G B y T := by
  intro j hj fj
  obtain ⟨k,ak,hk⟩ := ((ag.1 _).mp hg).compose h ((ag.1 _).mp hj)
  have kg := (ag.1 _).mpr ak
  have pr : Tower.Product s W A g j k := by
    intro u v w _ _ _ gu jv
    exact (ag.2 _ _ _).mpr ⟨kg,(hk _ _).mpr ⟨v,((ag.2 _ _ _).mp gu).2,((ag.2 _ _ _).mp jv).2⟩⟩
  obtain ⟨z,hz,jz⟩ := (iv.1 _ hj).1 _ hy
  have kz := iv.2.2 _ _ _ hg hj kg pr _ _ _ hx hy hz xy jz
  have agree : ∀ u v, s.mem u F → Graph s g u v → Graph s k u v := by
    intro u v hu gv
    obtain ⟨w,hw,gw⟩ := mt _ hu
    obtain rfl := (((ag.1 _).mp hg).2.2.2 _ _ _ _ gv gw).1.mp rfl
    exact (hk _ _).mpr ⟨v,gv,fj _ hw⟩
  obtain rfl := ea _ _ _ _ _ _ hx ff fx hg kg agree xy kz hy hz
  exact jz

theorem slice_sub {F' T' : M} (h : Models s) (ag : Automorphisms s W E G A)
    (rz : OnRank s G W A S Z B) (ea : Agreeing s G W Z B)
    (cl : Classes s G Z B O) (ff : Tower.Fin s W F)
    (mt : ∃ g, s.mem g G ∧ ∀ x, s.mem x F → ∃ y, s.mem y F' ∧ Graph s g x y)
    (a : SliceOf s G Z B O F T) (a' : SliceOf s G Z B O F' T') : Tower.Sub s T T' := by
  obtain ⟨g,hg,mg⟩ := mt
  have sy := simultaneous h ag rz rz
  have iv := inherited h rz
  intro R rt
  obtain ⟨ro,x,xr,xz,fx⟩ := (a _).mp rt
  obtain ⟨u,uz,ur⟩ := (cl _).mp ro
  obtain ⟨y,yz,xy⟩ := (iv.1 _ hg).1 _ xz
  have yr := (move_base sy uz ur xr y).mpr ⟨yz,g,hg,xy⟩
  exact (a' _).mpr ⟨ro,y,yr,yz,move_holds h ag iv ea ff hg mg xz yz xy fx⟩

theorem slices (h : Models s) (G W U Z B O : M) : ∃ I, Slices s G W U Z B O I := by
  obtain ⟨Q,hq⟩ := h.power O
  obtain ⟨I,hi⟩ : ∃ I, ∀ T, s.mem T I ↔ s.mem T Q ∧
    ∃ F, Tower.Fin s W F ∧ Tower.Sub s F U ∧ SliceOf s G Z B O F T := by separate_fo h
  refine ⟨I,fun T => (hi _).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨_,_,_,p⟩ := e
  exact (hq _).mpr (fun _ e => ((p _).mp e).1)

theorem slices_bound (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (rz : OnRank s G W A S Z B)
    (ea : Agreeing s G W Z B) (cl : Classes s G Z B O) (sl : Slices s G W U Z B O I)
    (pk : Pairable s K) (pp : Pairable s P) (pw : ∀ z, s.mem z P ↔ Tower.Sub s z K)
    (vi : ∀ x c, s.mem x U → Col s x c → s.mem c V) (ec : Embeds s V P) : Embeds s I P := by
  obtain ⟨p,pm⟩ := pk.2
  obtain ⟨q,qm⟩ := pp.2
  obtain ⟨l,tl,il⟩ := ec
  have cm : LabelMap s V P l := ⟨tl,il⟩
  obtain ⟨R,hr⟩ := TreeRec.pairBox h I P
  obtain ⟨j,hj⟩ : ∃ j, ∀ u, s.mem u j ↔ s.mem u R ∧
    ∃ T z F, u = s.pair T z ∧ Tower.Fin s W F ∧ Tower.Sub s F U ∧
      SliceOf s G Z B O F T ∧ Diagram s E F K V P l p q z := by separate_fo h
  apply tags_embed (f := j) h
  · intro T ht
    obtain ⟨F,ff,sf,a⟩ := (sl _).mp ht
    obtain ⟨z,zp,dz⟩ := diagram h E pk pm qm pw cm ff
    exact ⟨z,zp,(hj _).mpr ⟨hr _ _ ht zp,T,z,F,rfl,ff,sf,a,dz⟩⟩
  · intro T T' z _ _ zp tz tz'
    obtain ⟨_,_,_,F,e,ff,sf,a,dz⟩ := (hj _).mp tz
    obtain ⟨_,_,_,F',e',ff',sf',a',dz'⟩ := (hj _).mp tz'
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
    have mt := diagram_move h b ag vi cm pm qm pw sf sf' ff ff' zp dz dz'
    have mt' := diagram_move h b ag vi cm pm qm pw sf' sf ff' ff zp dz' dz
    exact h.ext fun x => ⟨slice_sub h ag rz ea cl ff mt a a' x,slice_sub h ag rz ea cl ff' mt' a' a x⟩

theorem slice_bound {Y : M} (h : Models s) (sy : Synchronous s G Z B Z B)
    (ng : ∃ g, s.mem g G) (cl : Classes s G Z B O)
    (a : SliceOf s G Z B O F T) (part : SupportedPart s G Z B F Y) (em : Embeds s Y P) :
    Embeds s T P := by
  apply embeds_trans h _ em
  obtain ⟨Q,hq⟩ := TreeRec.pairBox h T Y
  obtain ⟨j,hj⟩ : ∃ j, ∀ t, s.mem t j ↔ s.mem t Q ∧
    ∃ R x, t = s.pair R x ∧ s.mem x R := by separate_fo h
  apply tags_embed (f := j) h
  · intro R rt
    obtain ⟨_,x,xr,hx,fx⟩ := (a _).mp rt
    have xy := (part _).mpr ⟨hx,fx⟩
    exact ⟨x,xy,(hj _).mpr ⟨hq _ _ rt xy,R,x,rfl,xr⟩⟩
  · intro R V x rt vt xy rx vx
    obtain ⟨_,_,_,e,xr⟩ := (hj _).mp rx
    obtain ⟨_,_,_,e',xv⟩ := (hj _).mp vx
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
    obtain ⟨g,hg,xx⟩ := fix sy ng ((part _).mp xy).1
    exact (partition h sy ng cl).2.2.2 _ _ _ _ _ ((a _).mp rt).1 ((a _).mp vt).1 xr xv hg xx

end ZF.Orbit
