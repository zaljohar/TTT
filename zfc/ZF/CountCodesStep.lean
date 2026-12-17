import ZF.CountCodesBase
import ZF.RadiusBalls

/-! The incidence test recovers the indexed set of vertices exactly.
It also supplies a new equivariant vertex map for the next step. -/
namespace ZF.Orbit
open Stage Tower

variable {M : Type} {s : Str M} {W E G B X A Y C U V R F Z g x y z a b S : M}

theorem enc_reflect (h : Models s) (ag : Ray.Automorphisms s W E G B) (hg : s.mem g G)
    (iv : Invariant s G W B U) (jv : Invariant s G W B V)
    (ec : EmbCode s G W B U X A R) (sp : Spot s W E U V)
    (ff : Tower.Fin s W F) (fz : Tower.Fin s W Z) (sf : Tower.Sub s F V) (sz : Tower.Sub s Z V)
    (en : Enc s U X R E F a) (em : Enc s U X R E Z b)
    (cg : Carries s X A g a b) :
    Carries s W B g F Z := by
  have pg := (ag.permutations h).1 g hg
  have auto := (ag.1 _).mp hg
  intro x y hx hy xy
  constructor
  · intro xf
    apply (enc_char ec sp fz em (jv.2 _ _ _ hg (sf _ xf) hy xy)).mpr
    intro t v ht hv tv e
    obtain ⟨w,hw,wt⟩ := pg.2.1 _ (iv.1 _ ht)
    have wu := (stable_of_inv h ag iv g hg _ _ hw (iv.1 _ ht) wt).mpr ht
    obtain ⟨u,hu,wu'⟩ := ec.1 _ wu
    apply (cg _ _ hu hv (ec.2.2 _ _ _ _ _ hg wu ht hu hv wu' tv wt)).mp
    exact (en _).mpr ⟨hu,w,x,wu,xf,wu',
      (auto.2.2.2 _ _ _ _ ((ag.2 _ _ _).mp wt).2 ((ag.2 _ _ _).mp xy).2).2.mpr e⟩
  · intro yz
    apply (enc_char ec sp ff en ((stable_of_inv h ag jv g hg _ _ hx hy xy).mpr (sz _ yz))).mpr
    intro w u hw hu wu e
    obtain ⟨t,ht,wt⟩ := pg.1 _ (iv.1 _ hw)
    have tu := iv.2 _ _ _ hg hw ht wt
    obtain ⟨v,hv,tv⟩ := ec.1 _ tu
    apply (cg _ _ hu hv (ec.2.2 _ _ _ _ _ hg hw tu hu hv wu tv wt)).mpr
    exact (em _).mpr ⟨hv,t,y,tu,yz,tv,
      (auto.2.2.2 _ _ _ _ ((ag.2 _ _ _).mp wt).2 ((ag.2 _ _ _).mp xy).2).2.mp e⟩

theorem enc_mem (h : Models s) (ag : Ray.Automorphisms s W E G B)
    (iv : Invariant s G W B U) (ac : Action s G S X A) (ss : Supports s G W B S)
    (nx : Next s G S X A Y C) (ec : EmbCode s G W B U X A R)
    (ff : Tower.Fin s W F) (en : Enc s U X R E F z) : s.mem z Y := by
  obtain ⟨D,hd⟩ := stabilizer h G B F
  apply (nx.1 _).mpr
  refine ⟨fun x hx => ((en _).mp hx).1,D,(ss _).mpr ⟨F,ff,hd⟩,?_⟩
  intro g hg gd
  apply enc_carries h ag hg iv (ac.1 _ hg) ec ff ff en en
  have p := (ag.permutations h).1 _ hg
  have fix := ((hd _).mp gd).2
  intro x y hx hy xy
  constructor
  · intro xf
    obtain rfl := p.2.2.1 _ _ _ hx hy hx xy (fix _ xf)
    exact xf
  · intro yf
    obtain rfl := p.2.2.2 _ _ _ hx hy hy xy (fix _ yf)
    exact yf

theorem codes_step (h : Models s) (ag : Ray.Automorphisms s W E G B)
    (iv : Invariant s G W B U) (jv : Invariant s G W B V)
    (ac : Action s G S X A) (ss : Supports s G W B S)
    (nx : Next s G S X A Y C) (ec : EmbCode s G W B U X A R)
    (sp : Spot s W E U V) : HasCodes s G W B V Y C := by
  intro F ff sf
  obtain ⟨z,en⟩ := enc_exists h U X R E F
  have hz := enc_mem h ag iv ac ss nx ec ff en
  refine ⟨z,hz,fun g hg => (transfer h nx.2 hg hz hz).trans ?_⟩
  exact ⟨enc_reflect h ag hg iv jv ec sp ff ff sf sf en en,
    enc_carries h ag hg iv (ac.1 _ hg) ec ff ff en en⟩

def One (s : Str M) (U X R E x z : M) :=
  ∃ F, Adjoin s s.zero x F ∧ Enc s U X R E F z

theorem one_char (h : Models s) (jv : Invariant s G W B V) (hx : s.mem x V)
    (o : One s U X R E x z) (ec : EmbCode s G W B U X A R) (sp : Spot s W E U V)
    (hy : s.mem y V) :
    y = x ↔ ∀ w a, s.mem w U → s.mem a X → Graph s R w a →
      Ray.Edge s E w y → s.mem a z := by
  obtain ⟨F,p,en⟩ := o
  apply Iff.trans _ (enc_char ec sp (finIns (fin0 h W) (jv.1 _ hx) p) en hy)
  exact ⟨fun e => (p _).mpr (.inr e),fun e => ((p _).mp e).resolve_left (h.empty y)⟩

theorem next_code (h : Models s) (ag : Ray.Automorphisms s W E G B)
    (iv : Invariant s G W B U) (jv : Invariant s G W B V)
    (ac : Action s G S X A) (ss : Supports s G W B S)
    (nx : Next s G S X A Y C) (ec : EmbCode s G W B U X A R)
    (sp : Spot s W E U V) : ∃ Q, EmbCode s G W B V Y C Q := by
  obtain ⟨D,hd⟩ := TreeRec.pairBox h V Y
  obtain ⟨Q,hq⟩ : ∃ Q, ∀ t, s.mem t Q ↔ s.mem t D ∧
    ∃ v z, t = s.pair v z ∧ One s U X R E v z := by separate_fo h
  have entry (x y) (xy : Graph s Q x y) : One s U X R E x y := by
    obtain ⟨_,v,z,e,o⟩ := (hq _).mp xy
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact o
  refine ⟨Q,?_,?_,?_⟩
  · intro v hv
    obtain ⟨F,p⟩ := h.adjoin s.zero v
    obtain ⟨z,en⟩ := enc_exists h U X R E F
    have hz := enc_mem h ag iv ac ss nx ec (finIns (fin0 h W) (jv.1 _ hv) p) en
    exact ⟨z,hz,(hq _).mpr ⟨hd _ _ hv hz,v,z,rfl,F,p,en⟩⟩
  · intro v w x y hv hw _ _ vx wy
    constructor
    · rintro rfl
      obtain ⟨F,p,en⟩ := entry _ _ vx
      obtain ⟨Z,q,em⟩ := entry _ _ wy
      obtain rfl := h.ext fun t => (p t).trans (q t).symm
      exact h.ext fun t => (en t).trans (em t).symm
    · rintro rfl
      exact (one_char h jv hw (entry _ _ wy) ec sp hv).mpr
        ((one_char h jv hv (entry _ _ vx) ec sp hv).mp rfl)
  · intro g v w x y hg hv hw hx hy vx wy vw
    obtain ⟨F,p,en⟩ := entry _ _ vx
    obtain ⟨Z,q,em⟩ := entry _ _ wy
    apply (transfer h nx.2 hg hx hy).mpr
    apply enc_carries h ag hg iv (ac.1 _ hg) ec (finIns (fin0 h W) (jv.1 _ hv) p)
      (finIns (fin0 h W) (jv.1 _ hw) q) en em
    have pg := (ag.permutations h).1 _ hg
    intro t u ht hu tu
    constructor
    · intro e
      obtain rfl := ((p _).mp e).resolve_left (h.empty t)
      exact (q _).mpr (.inr (pg.2.2.1 _ _ _ ht hu (jv.1 _ hw) tu vw))
    · intro e
      obtain rfl := ((q _).mp e).resolve_left (h.empty u)
      exact (p _).mpr (.inr (pg.2.2.2 _ _ _ ht (jv.1 _ hv) hu tu vw))

theorem spot_next {N L D J P n : M} (h : Models s) (b : Ray.Built s N L P D J W E)
    (t : Ray.Tail s W U) (w : Ray.Widen s W n U V) : Spot s W E U V := by
  intro F x ff hx no
  obtain ⟨c,hc,allU,allow⟩ := w.next h b t hx
  have xw := ((w _).mp hx).1
  obtain ⟨T,p⟩ := h.adjoin F x
  obtain ⟨Z,q⟩ := h.adjoin s.zero x
  obtain ⟨v,hv,cv,_,e⟩ := Ray.freshPoint h b T Z c (finIns ff xw p) hc
  refine ⟨v,allU _ hv cv,?_,?_⟩
  · obtain ⟨_,_,_,_,d,dx,_⟩ := b.position xw
    exact (e _ _ ((p _).mpr (.inr rfl)) dx).mpr ⟨allow _ dx,(q _).mpr (.inr rfl)⟩
  · intro y hy vy
    obtain ⟨_,_,_,_,d,dy,_⟩ := b.position (ff.1 _ hy)
    have yz := ((e _ _ ((p _).mpr (.inl hy)) dy).mp vy).2
    obtain rfl := ((q _).mp yz).resolve_left (h.empty y)
    exact no hy

end ZF.Orbit
