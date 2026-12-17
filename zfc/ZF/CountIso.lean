import ZF.CountDiagram

/-! Equal encodings determine a colour- and edge-preserving partial
isomorphism. The model's extension theorem acts on the coded graph. -/
namespace ZF.Orbit
open Stage Tower Ray
variable {M : Type} (s : Str M)

def MatchLabel (F T K r t x y : M) :=
  s.mem x F ∧ s.mem y T ∧ ∃ u, s.mem u K ∧ Graph s r x u ∧ Graph s t y u

variable {s} {N L C D J W E G A U F K P r t p q V l T Q H R x y w z : M}

theorem match_colour (h : Models s) (b : Built s N L C D J W E)
    (vi : ∀ x c, s.mem x U → Col s x c → s.mem c V)
    (sp : Tower.Sub s F U) (sq : Tower.Sub s T U)
    (ff : Tower.Fin s W F) (ft : Tower.Fin s W T)
    (cm : LabelMap s V P l) (pm : PairingMap s K p)
    (pw : ∀ z, s.mem z P ↔ Tower.Sub s z K)
    (cf : Paint s F K V P r l p Q) (ct : Paint s T K V P t l p Q)
    (xy : MatchLabel s F T K r t x y) : ∀ c, Col s x c ↔ Col s y c := by
  obtain ⟨xf,yt,u,hu,xu,yu⟩ := xy
  obtain ⟨_,_,_,_,c,cx,_⟩ := b.position (ff.1 _ xf)
  obtain ⟨_,_,_,_,d,dy,_⟩ := b.position (ft.1 _ yt)
  have cv := vi _ _ (sp _ xf) cx
  have dv := vi _ _ (sq _ yt) dy
  obtain ⟨a,ha,ca⟩ := cm.1 _ cv
  obtain ⟨e,he,de⟩ := cm.1 _ dv
  have ae : a = e := by
    apply h.ext
    intro v
    by_cases hv : s.mem v K
    · obtain ⟨z,hz,pz⟩ := pm.1 _ _ hu hv
      exact (cf _ _ _ _ _ _ xf hu cv ha hv hz xu cx ca pz).trans
        (ct _ _ _ _ _ _ yt hu dv he hv hz yu dy de pz).symm
    · exact iff_of_false (fun va => hv ((pw _).mp ha _ va)) (fun ve => hv ((pw _).mp he _ ve))
  obtain rfl := (cm.2 _ _ _ _ cv dv ha he ca de).mpr ae
  exact fun _ => ⟨fun c' => cx.unique h c' ▸ dy,fun d' => dy.unique h d' ▸ cx⟩

theorem match_edges (pm : PairingMap s K p)
    (rf : LabelMap s F K r) (rt : LabelMap s T K t)
    (df : Draw s E F K r p H) (dt : Draw s E T K t p H)
    (xy : MatchLabel s F T K r t x y) (wz : MatchLabel s F T K r t w z) :
    (x = w ↔ y = z) ∧ (Edge s E x w ↔ Edge s E y z) := by
  obtain ⟨xf,yt,u,hu,xu,yu⟩ := xy
  obtain ⟨wf,zt,v,hv,wv,zv⟩ := wz
  obtain ⟨a,ha,uv⟩ := pm.1 _ _ hu hv
  exact ⟨(rf.2 _ _ _ _ xf wf hu hv xu wv).trans (rt.2 _ _ _ _ yt zt hu hv yu zv).symm,
    (df _ _ _ _ _ xf wf hu hv ha xu wv uv).trans (dt _ _ _ _ _ yt zt hu hv ha yu zv uv).symm⟩

theorem diagram_move (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (vi : ∀ x c, s.mem x U → Col s x c → s.mem c V)
    (cm : LabelMap s V P l) (pm : PairingMap s K p) (qm : PairingMap s P q)
    (pw : ∀ z, s.mem z P ↔ Tower.Sub s z K)
    (sp : Tower.Sub s F U) (sq : Tower.Sub s T U)
    (ff : Tower.Fin s W F) (ft : Tower.Fin s W T)
    (zp : s.mem z P) (a : Diagram s E F K V P l p q z) (a' : Diagram s E T K V P l p q z) :
    ∃ g, s.mem g G ∧ ∀ x, s.mem x F → ∃ y, s.mem y T ∧ Graph s g x y := by
  obtain ⟨r,D₁,H₁,Q₁,w₁,rf,uf,df,cf,d₁,h₁,q₁,w₁p,c₁,z₁⟩ := a
  obtain ⟨t,D₂,H₂,Q₂,w₂,rt,ut,dt,ct,d₂,h₂,q₂,w₂p,c₂,z₂⟩ := a'
  obtain ⟨rfl,rfl⟩ := qm.2 _ _ _ _ _ w₁p q₁ w₂p q₂ zp z₁ z₂
  obtain ⟨rfl,rfl⟩ := qm.2 _ _ _ _ _ d₁ h₁ d₂ h₂ w₁p c₁ c₂
  obtain ⟨B,hb⟩ := TreeRec.pairBox h F T
  obtain ⟨m,hm⟩ : ∃ m, ∀ u, s.mem u m ↔ s.mem u B ∧
    ∃ x y, u = s.pair x y ∧ MatchLabel s F T K r t x y := by separate_fo h
  have read (x y) (xy : Graph s m x y) : MatchLabel s F T K r t x y := by
    obtain ⟨_,_,_,e,ml⟩ := (hm _).mp xy
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact ml
  have part : FinPartial s W E m := by
    refine ⟨?_,fun _ _ _ _ xy wz => match_edges pm rf rt df dt (read _ _ xy) (read _ _ wz),?_⟩
    · intro u um
      obtain ⟨_,x,y,rfl,ml⟩ := (hm _).mp um
      exact ⟨x,y,rfl,ff.1 _ ml.1,ft.1 _ ml.2.1,match_colour h b vi sp sq ff ft cm pm pw cf ct ml⟩
    · obtain ⟨Y,fy,sy,ty⟩ := finUnion h ff ft
      exact ⟨Y,fy,fun _ _ xy => ⟨sy _ (read _ _ xy).1,ty _ (read _ _ xy).2.1⟩⟩
  obtain ⟨g,hg,ext⟩ := finiteExtension h b ag m part
  refine ⟨g,hg,?_⟩
  intro x hx
  obtain ⟨u,hu,xu⟩ := rf.1 _ hx
  obtain ⟨_,y,hy,yu⟩ := (ut _).mp ((uf _).mpr ⟨hu,x,hx,xu⟩)
  exact ⟨y,hy,ext _ ((hm _).mpr ⟨hb _ _ hx hy,x,y,rfl,hx,hy,u,hu,xu,yu⟩)⟩

end ZF.Orbit
