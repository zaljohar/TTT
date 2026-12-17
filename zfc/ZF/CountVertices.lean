import ZF.CountFixed
import ZF.BethLimit

/-! Explicit ways to fit finite supports, pairs and finite stages of the
power hierarchy into the vertex carrier. -/
namespace ZF.Orbit
open Tower Stage Ray
variable {M : Type} {s : Str M} {N L C D J W E G A S X O V K i F x y f : M}

theorem beth_to_vertices (h : Models s) (b : Built s N L C D J W E)
    (ni : Num s i) (gr : Graph s L i K) : Embeds s K W := by
  obtain ⟨j,sj⟩ := h.adjoin i i
  obtain ⟨k,sk⟩ := h.adjoin j j
  have nk := succNum h (succNum h ni sj) sk
  obtain ⟨H,hh⟩ := b.powers.2.1 _ nk
  have kh := (hh _).mpr rfl
  have sub := (Beth.ascends h (Beth.num_tr h b.omega) b.powers _ nk _ kh).2 i K
    ((sk _).mpr (.inl (succMem sj))) gr
  obtain ⟨p,hp⟩ : ∃ p, ∀ t, s.mem t p ↔ ∃ x, s.mem x K ∧
      t = s.pair x (Point s s.zero (Extra s k x) s.zero s.zero) := by
    replace_fo h
    exact fun _ _ => ⟨_,rfl,fun _ e => e⟩
  refine ⟨p,?_,?_⟩
  · intro x hx
    have cc : s.mem (Extra s k x) C := (b.palette _).mpr (.inr
      ⟨k,H,x,(b.omega _).mpr nk,⟨i,j,succMem sj,succMem sk⟩,kh,sub _ hx,rfl⟩)
    exact ⟨_,b.point (numZero s) ((b.addresses.2.2.1 N).mpr rfl) cc
      ((b.omega _).mpr (numZero s)) (fun _ e => (h.empty _ e).elim),(hp _).mpr ⟨x,hx,rfl⟩⟩
  · intro x y u v _ _ _ _ xu yv
    obtain ⟨_,_,e⟩ := (hp _).mp xu
    obtain ⟨_,_,e'⟩ := (hp _).mp yv
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
    exact ⟨by rintro rfl; rfl,fun eq =>
      (h.pair_inj.mp (h.pair_inj.mp ((point_inj h).mp eq).2.1).2).2⟩

theorem encode_support (h : Models s) (b : Built s N L C D J W E)
    (ff : Tower.Fin s W F) : ∃ i, s.mem (Point s i (Base s s.zero s.zero) s.zero F) W := by
  obtain ⟨i,ni,bd⟩ := finBound h b ff
  obtain ⟨B,hb⟩ := getAddr b.addresses ni
  have eq := b.spec i B ((b.omega _).mpr ni) hb
  exact ⟨i,b.point ni hb (b.base (numZero s) (numZero s))
    ((eq _).mpr (.inl ((b.omega _).mpr (numZero s)))) (fun x hx => (eq _).mpr (.inr (bd _ hx)))⟩

theorem vertex_pair (h : Models s) (b : Built s N L C D J W E) : Pairable s W := by
  obtain ⟨u,su⟩ := h.adjoin s.zero s.zero
  have nz := (b.omega _).mpr (numZero s)
  have nu := (b.omega _).mpr (succNum h (numZero s) su)
  have cw := b.base (numZero s) (numZero s)
  have ds := (b.addresses.2.2.1 N).mpr rfl
  have no : Ray.Sub s s.zero N := fun _ e => (h.empty _ e).elim
  obtain ⟨Q,hq⟩ := Tower.bound h W W
  obtain ⟨p,hp⟩ : ∃ p, ∀ t, s.mem t p ↔ s.mem t Q ∧
      ∃ x y z i c T, t = s.pair x (s.pair y z) ∧ z = Point s i c x T ∧ Single s y T := by separate_fo h
  refine ⟨⟨_,_,b.point (numZero s) ds cw nz no,b.point (numZero s) ds cw nu no,
    fun e => (show u ≠ s.zero from fun q => h.empty s.zero (q ▸ (succMem (s:=s) (n:=s.zero) (k:=u) su))) ((point_inj h).mp e).2.2.1.symm⟩,p,?_,?_⟩
  · intro x y hx hy
    obtain ⟨D',hd⟩ := h.adjoin s.zero x
    obtain ⟨F,hf⟩ := h.adjoin D' y
    obtain ⟨i,ni,bd⟩ := finBound h b (finIns (finIns (fin0 h W) hx hd) hy hf)
    obtain ⟨B,hb⟩ := getAddr b.addresses ni
    have sub : Tower.Sub s F B := fun t ht =>
      (b.spec i B ((b.omega _).mpr ni) hb _).mpr (.inr (bd _ ht))
    obtain ⟨T,ht⟩ := h.pairing y y
    have st : Single s y T := fun z => (ht z).trans (by simp)
    have zw := b.point ni hb cw (sub _ ((hf _).mpr (.inl ((hd _).mpr (.inr rfl)))))
      (show Ray.Sub s T B from fun t et =>
        sub _ ((hf _).mpr (.inr ((st _).mp et))))
    exact ⟨_,zw,(hp _).mpr ⟨hq _ _ _ hx hy zw,x,y,_,i,_,T,rfl,rfl,st⟩⟩
  · intro x y v w z _ _ _ _ _ a a'
    obtain ⟨_,_,_,_,i,c,T,e,q,st⟩ := (hp _).mp a
    obtain ⟨_,_,_,_,j,d,R,e',q',sr⟩ := (hp _).mp a'
    obtain ⟨rfl,ee⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp ee
    obtain ⟨rfl,ee'⟩ := h.pair_inj.mp e'
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp ee'
    obtain ⟨_,_,xv,rfl⟩ := (point_inj h).mp (q.symm.trans q')
    exact ⟨xv,(sr _).mp ((st _).mpr rfl)⟩

theorem base_upper (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (t : Tail s W X) (sf : Tower.Sequence s G S X A f)
    (cl : Classes s G X A O) (vi : ∀ x c, s.mem x X → Col s x c → s.mem c V)
    (em : Embeds s V K) : Embeds s O K := by
  have rx : OnRank s G W A S X A := ⟨X,f,s.zero,t.inv h b ag,sf,numZero s,(sf.1.2.2.1 _).mpr rfl⟩
  have pt := partition h (simultaneous h ag rx rx) (identity_member h ag) cl
  obtain ⟨P,hp⟩ := TreeRec.pairBox h O V
  obtain ⟨a,ha⟩ : ∃ a, ∀ z, s.mem z a ↔ s.mem z P ∧
    ∃ U c x, z = s.pair U c ∧ s.mem x X ∧ ClassOf s G X A x U ∧ Col s x c := by separate_fo h
  apply embeds_trans h _ em
  apply tags_embed (f := a) h
  · intro U hu
    obtain ⟨x,hx,ux⟩ := (cl _).mp hu
    obtain ⟨_,_,_,_,c,cx,_⟩ := b.position (t.1 _ hx)
    exact ⟨c,vi _ _ hx cx,(ha _).mpr ⟨hp _ _ hu (vi _ _ hx cx),U,c,x,rfl,hx,ux,cx⟩⟩
  · intro U T c hu ht _ uc tc
    obtain ⟨_,_,_,x,e,hx,ux,cx⟩ := (ha _).mp uc
    obtain ⟨_,_,_,y,e',hy,ty,cy⟩ := (ha _).mp tc
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
    obtain ⟨a',ma⟩ := moveOne h s.zero x y
    obtain ⟨g,hg,ext⟩ := finiteExtension h b ag a'
      (movePartial h b (fin0 h W) (t.1 _ hx) (t.1 _ hy) (h.empty x) (h.empty y) cx cy
        (fun _ e => (h.empty _ e).elim) ma)
    have sy := simultaneous h ag rx rx
    have ng := identity_member h ag
    exact pt.2.2.2 _ _ _ _ _ hu ht ((ux _).mpr ⟨hx,fix sy ng hx⟩) ((ty _).mpr ⟨hy,fix sy ng hy⟩)
      hg ((ag.2 _ _ _).mpr ⟨hg,ext _ ((ma _).mpr (.inr rfl))⟩)
end ZF.Orbit
