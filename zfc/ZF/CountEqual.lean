import ZF.CountUpper
import ZF.StabUnions

/-! Exact sizes of the orbits of a pointwise stabilizer and its fixed
points on the next rank. The comparison set K is any pairing set with
the cardinality of the current orbit set. -/
namespace ZF.Orbit
open Stage Tower Ray
variable {M : Type} {s : Str M} {N L C D J W E G A S X f n j H U Y B Z B' O K P F T R I : M}

theorem stab_sync (h : Models s) (ag : Automorphisms s W E G A)
    (iv : Inherited s G W A Y B) (ff : Tower.Fin s W F) (st : Stabilizer s G A F R) :
    (∃ g, s.mem g R) ∧ Synchronous s R Y B Y B := by
  obtain ⟨e,he,fe⟩ := identityAuto h ag
  refine ⟨⟨e,(st _).mpr ⟨he,fun _ hx => (ag.2 _ _ _).mpr ⟨he,fe _ (ff.1 _ hx)⟩⟩⟩,
    fun g gr => ⟨iv.1 _ ((st _).mp gr).1,iv.1 _ ((st _).mp gr).1⟩,?_,?_⟩
  · intro g gr
    obtain ⟨hg,fg⟩ := (st _).mp gr
    obtain ⟨u,hu,gu⟩ := (ag.permutations h).2.1 _ hg
    have iu := iv.2.1 _ _ hg hu gu
    exact ⟨u,(st _).mpr ⟨hu,fun x hx =>
      (gu _ _ (ff.1 _ hx) (ff.1 _ hx)).mp (fg _ hx)⟩,iu,iu⟩
  · intro g u gr ur
    obtain ⟨hg,fg⟩ := (st _).mp gr
    obtain ⟨hu,fu⟩ := (st _).mp ur
    obtain ⟨k,ak,hk⟩ := ((ag.1 _).mp hg).compose h ((ag.1 _).mp hu)
    have kg := (ag.1 _).mpr ak
    have pr : Tower.Product s W A g u k := by
      intro x y z _ _ _ gx uy
      exact (ag.2 _ _ _).mpr ⟨kg,(hk _ _).mpr ⟨y,((ag.2 _ _ _).mp gx).2,((ag.2 _ _ _).mp uy).2⟩⟩
    have ip := iv.2.2 _ _ _ hg hu kg pr
    exact ⟨k,(st _).mpr ⟨kg,fun _ hx =>
      pr _ _ _ (ff.1 _ hx) (ff.1 _ hx) (ff.1 _ hx) (fg _ hx) (fu _ hx)⟩,ip,ip⟩

theorem refine_orbits (h : Models s) (sy : Synchronous s G Y B Y B)
    (ng : ∃ g, s.mem g G) (su : Synchronous s R Y B Y B)
    (nr : ∃ g, s.mem g R) (sub : Tower.Sub s R G)
    (cl : Classes s G Y B O) (cr : Classes s R Y B I) : Embeds s O I := by
  obtain ⟨Q,hq⟩ := TreeRec.pairBox h O I
  obtain ⟨a,ha⟩ : ∃ a, ∀ z, s.mem z a ↔ s.mem z Q ∧
    ∃ U V x, z = s.pair U V ∧ s.mem x U ∧ s.mem x V := by separate_fo h
  have pr := partition h su nr cr
  have pg := partition h sy ng cl
  apply tags_embed h (f := a)
  · intro U uo
    obtain ⟨x,hx,xu⟩ := (cl _).mp uo
    obtain ⟨V,vi,xv⟩ := pr.2.1 _ hx
    exact ⟨V,vi,(ha _).mpr ⟨hq _ _ uo vi,U,V,x,rfl,(xu _).mpr ⟨hx,fix sy ng hx⟩,xv⟩⟩
  · intro U T V uo to' vi uv tv
    obtain ⟨_,_,_,x,e,xu,xv⟩ := (ha _).mp uv
    obtain ⟨_,_,_,y,e',yt,yv⟩ := (ha _).mp tv
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
    obtain ⟨g,gr,xy⟩ := pr.2.2.1 _ _ _ vi xv yv
    exact pg.2.2.2 _ _ _ _ _ uo to' xu yt (sub _ gr) xy

theorem stab_orbits_upper (h : Models s) (ag : Automorphisms s W E G A)
    (su : Synchronous s R Y B Y B) (nr : ∃ g, s.mem g R)
    (st : Stabilizer s G A F R) (cr : Classes s R Y B I) (tg : SuborbitTags s G Y B F K f) :
    Embeds s I K := by
  obtain ⟨Q,hq⟩ := TreeRec.pairBox h I K
  obtain ⟨a,ha⟩ : ∃ a, ∀ z, s.mem z a ↔ s.mem z Q ∧
    ∃ U c x, z = s.pair U c ∧ s.mem x U ∧ Graph s f x c := by separate_fo h
  have pr := partition h su nr cr
  apply tags_embed h (f := a)
  · intro U ui
    obtain ⟨x,hx,xu⟩ := (cr _).mp ui
    obtain ⟨c,ck,xc⟩ := tg.1 _ hx
    exact ⟨c,ck,(ha _).mpr ⟨hq _ _ ui ck,U,c,x,rfl,(xu _).mpr ⟨hx,fix su nr hx⟩,xc⟩⟩
  · intro U V c ui vi ck uc vc
    obtain ⟨_,_,_,x,e,xu,xc⟩ := (ha _).mp uc
    obtain ⟨_,_,_,y,e',yv,yc⟩ := (ha _).mp vc
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
    obtain ⟨g,hg,fg,xy⟩ := tg.2 _ _ _ (pr.1 _ ui _ xu) (pr.1 _ vi _ yv) ck xc yc
    exact pr.2.2.2 _ _ _ _ _ ui vi xu yv ((st _).mpr ⟨hg,fun _ hx => (ag.2 _ _ _).mpr ⟨hg,fg _ hx⟩⟩) xy

theorem fixed_lower (h : Models s) (sy : Synchronous s G Y B Z B')
    (ng : ∃ g, s.mem g G) (ns : ∃ U, s.mem U S) (nx : Tower.Next s G S Y B Z B')
    (cl : Classes s G Y B O) (pw : ∀ z, s.mem z P ↔ Tower.Sub s z K)
    (ko : Embeds s K O) (pt : SupportedPart s G Z B' F T) : Embeds s P T := by
  obtain ⟨V,hv⟩ := h.power O
  apply embeds_trans h (Stab.power_embed h ko (P := P) (T := V) pw hv)
  obtain ⟨Q,hq⟩ := TreeRec.pairBox h V T
  obtain ⟨a,ha⟩ : ∃ a, ∀ z, s.mem z a ↔ s.mem z Q ∧
    ∃ U x, z = s.pair U x ∧ Stab.Expand s Y s.zero U x := by separate_fo h
  have pg := partition h sy ng cl
  apply tags_embed h (f := a)
  · intro U uv
    obtain ⟨x,xu⟩ : ∃ x, Stab.Expand s Y s.zero U x := by unfold Stab.Expand; separate_fo h
    obtain ⟨xz,fx⟩ := Stab.union_point h nx ns pg ((hv _).mp uv) xu
    have xt := (pt _).mpr ⟨xz,fun _ hg _ => fx _ hg⟩
    exact ⟨x,xt,(ha _).mpr ⟨hq _ _ uv xt,U,x,rfl,xu⟩⟩
  · intro U R x uv rv _ ux rx
    obtain ⟨_,_,_,e,xu⟩ := (ha _).mp ux
    obtain ⟨_,_,_,e',xr⟩ := (ha _).mp rx
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
    exact Stab.recover_union h sy ng cl ((hv _).mp uv) ((hv _).mp rv) xu xr

theorem orbit_fixed (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (ss : Tower.Supports s G W A S)
    (t : Tail s W X) (sf : Tower.Sequence s G S X A f)
    (nn : Num s n) (sj : Succ s n j)
    (vx : Tower.value s f n Y B) (vy : Tower.value s f j Z B')
    (cl : Classes s G Y B O) (pk : Pairable s K)
    (pw : ∀ z, s.mem z P ↔ Tower.Sub s z K) (ok : Embeds s O K) (ko : Embeds s K O)
    (ff : Tower.Fin s W F) (st : Stabilizer s G A F R) (cr : Classes s R Y B I)
    (pt : SupportedPart s G Z B' F T) : (∃ p, CleanBij s I O p) ∧ ∃ q, CleanBij s T P q := by
  obtain ⟨H,a⟩ := balls h W X
  obtain ⟨U,hu⟩ := a.2.1 _ nn
  have loc := localize h b ag ss t sf a nn ((hu _).mpr rfl) vx
  have ry : OnRank s G W A S Y B := ⟨X,f,n,t.inv h b ag,sf,nn,vx⟩
  have rz : OnRank s G W A S Z B' := ⟨X,f,j,t.inv h b ag,sf,succNum h nn sj,vy⟩
  obtain ⟨r,tr⟩ := suborbitTags h b ag ry (agreeing h ag t sf nn vx) loc ff pk cl ok
  obtain ⟨nr,su⟩ := stab_sync h ag (inherited h ry) ff st
  have ng := identity_member h ag
  have io := embeds_trans h (stab_orbits_upper h ag su nr st cr tr) ko
  have oi := refine_orbits h (simultaneous h ag ry ry) ng su nr (fun _ e => ((st _).mp e).1) cl cr
  have nx := Tower.succession h sf.1 nn sj vx vy
  have tp := fixed_bound h nx tr pw (fun _ e => ((pt _).mp e).1) (fun _ e => ((pt _).mp e).2)
  have pT := fixed_lower h (simultaneous h ag ry rz) ng
    ⟨R,(ss _).mpr ⟨F,ff,st⟩⟩ nx cl pw ko pt
  exact ⟨bernstein h I O io oi,bernstein h T P tp pT⟩

def ExactCounts (s : Str M) :=
  ∀ N L C D J W E G A S X f n j Y B Z B' O K P F R I T,
    Built s N L C D J W E → Automorphisms s W E G A → Tower.Supports s G W A S →
    Tail s W X → Tower.Sequence s G S X A f → Num s n → Succ s n j →
    Tower.value s f n Y B → Tower.value s f j Z B' →
    Classes s G Y B O → Pairable s K → (∀ z, s.mem z P ↔ Tower.Sub s z K) →
    Embeds s O K → Embeds s K O → Tower.Fin s W F → Stabilizer s G A F R →
    Classes s R Y B I → SupportedPart s G Z B' F T →
    (∃ p, CleanBij s I O p) ∧ ∃ q, CleanBij s T P q

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def exactSentence : Sentence ExactCounts := by reify_fo
theorem pure_exact_closed : (purify exactSentence.form).Closed := by
  apply purify_closed
  check_fo_closed

theorem pure_exact : Proves PureZFC (purify exactSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro M _ r h v
  apply (exactSentence.correct _ _).mpr
  intro N L C D J W E G A S X f n j Y B Z B' O K P F R I T b ag ss t sf nn sj vx vy cl pk pw ok ko ff st cr pt
  exact orbit_fixed h b ag ss t sf nn sj vx vy cl pk pw ok ko ff st cr pt

end ZF.Orbit
