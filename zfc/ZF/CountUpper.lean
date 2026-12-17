import ZF.CountCover

/-! The orbit bound for one arbitrary internal successor stage.
Every orbit meets a slice indexed by a finite support diagram. -/
namespace ZF.Orbit
open Tower Stage Ray
variable {M : Type} {s : Str M} {N L C D J W E G A S X Y B Z B' H U O O' K P V f n j : M}

theorem step_upper (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (ss : Tower.Supports s G W A S)
    (t : Tail s W X) (sf : Tower.Sequence s G S X A f) (a : Balls s W X H)
    (nn : Num s n) (sj : Succ s n j) (vx : Tower.value s f n Y B)
    (vy : Tower.value s f j Z B') (hu : Graph s H j U)
    (cl : Classes s G Y B O) (cl' : Classes s G Z B' O')
    (pk : Pairable s K) (pp : Pairable s P) (pw : ∀ z, s.mem z P ↔ Tower.Sub s z K)
    (em : Embeds s O K) (vi : ∀ x c, s.mem x U → Col s x c → s.mem c V)
    (ec : Embeds s V P) : Embeds s O' P := by
  have nj := succNum h nn sj
  have rz : OnRank s G W A S Z B' := ⟨X,f,j,t.inv h b ag,sf,nj,vy⟩
  have sy := simultaneous h ag rz rz
  have ng := identity_member h ag
  have loc := localize h b ag ss t sf a nj hu vy
  obtain ⟨I,sl⟩ := slices h G W U Z B' O'
  have ip := slices_bound h b ag rz (agreeing h ag t sf nj vy) cl' sl pk pp pw vi ec
  apply coverBound h pp _ _ ip
  · intro T ht
    obtain ⟨F,ff,_,st⟩ := (sl _).mp ht
    obtain ⟨R,pr⟩ : ∃ R, SupportedPart s G Z B' F R := by unfold SupportedPart; separate_fo h
    exact slice_bound h sy ng cl' st pr (support_upper h b ag ss t sf a nn sj vx vy cl pk pw em ff pr)
  · intro T ht
    obtain ⟨_,_,_,st⟩ := (sl _).mp ht
    exact fun _ e => ((st _).mp e).1
  · intro R ro
    obtain ⟨x,hx,xr⟩ := (cl' _).mp ro
    obtain ⟨F,ff,sf',fx⟩ := loc _ hx
    obtain ⟨T,st⟩ : ∃ T, SliceOf s G Z B' O' F T := by unfold SliceOf; separate_fo h
    exact ⟨T,(sl _).mpr ⟨F,ff,sf',st⟩,(st _).mpr ⟨ro,x,(xr _).mpr ⟨hx,fix sy ng hx⟩,hx,fx⟩⟩

end ZF.Orbit
