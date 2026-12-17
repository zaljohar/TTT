import ZF.EstimateBase
import ZF.Stab
import ZF.StabVisible

/-!
# Matching across a positive gap

For a cut (a,b), the retained coordinate of b becomes a+1. The
uncut coordinate is b. Both predecessor orbit sets see all the
extra colours on the ray b−1. Their successor balls agree, and the
power stage at b bounds the successor orbit sets. This puts the two
towers under the proved stabilizer matching theorem.
-/
namespace ZF.Estimate
open Stage Tower Orbit Ray Restore
variable {M : Type} {s : Str M} {N L C D J W E G A S K I a k n m P X f H V T Y B O Q : M}

private lemma gap_side (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (fam : Family s G W A S K)
    (cp : Counts s I P) (reg : Region s W P X) (gf : Graph s K X f)
    (bl : Balls s W X H) (hv : Graph s H m V)
    (na : Num s a) (ai : s.mem a I) (pa : Graph s P a m)
    (sn : Succ s n m) (nz : n ≠ s.zero) (sk : Succ s k a)
    (lk : Large s k) (kq : Graph s L k Q)
    (vy : value s f m Y B) (dy : Classes s G Y B O) (up : Embeds s O T) :
    Stab.Side s G W A S V Q T Y B O := by
  obtain ⟨_,_,_,eq,sf⟩ := (fam.2.2.1 _).mp gf
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  have nn := numLt h (count_num h cp na pa) (succMem sn)
  obtain ⟨U,R,vu,_⟩ := sf.2.1 n nn
  obtain ⟨F,du⟩ := classes h G U R
  have low := Stab.beth_lower h b ag fam.1 cp reg sf na ai pa sn sk lk kq vu du
  exact ⟨X,f,H,n,m,U,R,F,regionTail h reg,sf,bl,nn,nz,sn,hv,vu,vy,du,dy,low,up⟩

theorem gaps (h : Models s) (b : Ray.Built s N L C D J W E)
    (ag : Ray.Automorphisms s W E G A) (fam : Tower.Family s G W A S K)
    (u : Upper s N L W G A S K) : Restore.Gaps s N W G K := by
  intro a r I X B Y F O T na nr ar az gap cut' vx vy dx dy
  obtain ⟨k,nk,sk⟩ := (splitNum h nr).resolve_left (fun e => h.empty _ (e ▸ ar))
  have ak : s.mem a k := ((sk _).mp ar).resolve_right (fun e => gap (e.symm ▸ sk))
  have kz : k ≠ s.zero := fun e => h.empty _ (e ▸ ak)
  obtain ⟨j,_,sj⟩ := (splitNum h na).resolve_left az
  have lk : Large s k := ⟨j,a,succMem sj,ak⟩
  obtain ⟨Q,hq⟩ := b.powers.2.1 k nk
  obtain ⟨Z,hz⟩ := b.powers.2.1 r nr
  have kq := (hq _).mpr rfl
  have rz := (hz _).mpr rfl
  have pow := (b.powers.2.2.2 _ _ _ _ nk sk kq).mp rz
  have pk := pairable_beth h b k Q nk kq
  have rn := (b.omega _).mpr nr
  have ri := (cut' _).mpr ⟨rn,fun e => h.mem_irrefl _ e.2⟩
  have tail (i) (ni : Num s i) (ir : s.mem r i) : s.mem i I ↔ s.mem i N := by
    rw [cut']
    exact and_iff_left (fun e => h.mem_irrefl _ ((numGood h ni).1 _ _ ir e.2))
  have next (i) (si : Succ s r i) := (b.omega _).mpr (succNum h nr si)
  have ux := u I r k Z X B O nr ri sk rz
    (fun i si => (tail i (succNum h nr si) (succMem si)).mpr (next i si)) vx dx
  have uy := u N r k Z Y F T nr rn sk rz next vy dy
  obtain ⟨P,U,f,n,cp,reg,gf,pr,vu⟩ := vx
  obtain ⟨R,V,g,m,cq,reg',gg,qr,vv⟩ := vy
  have fr := full h b.omega nr
  obtain ⟨l,sl⟩ := h.adjoin a a
  have ok : Usable s a r := ⟨na,nr,ar,.inl az⟩
  obtain rfl := (profile h b.omega cp).2.2 _ _ _ pr (countCut h cp fr cut' ok sl)
  have m_eq : m = r := (profile h b.omega cq).2.2 _ _ _ qr (countFull h cq fr nr)
  subst m
  obtain ⟨H,bl⟩ := balls h W U
  obtain ⟨H',bl'⟩ := balls h W V
  obtain ⟨M₁,hm⟩ := bl.2.1 _ (count_num h cp nr pr)
  obtain ⟨M₂,hm'⟩ := bl'.2.1 _ nr
  have ev := (hm M₁).mpr rfl
  have ev' := (hm' M₂).mpr rfl
  obtain rfl := equalBalls h b cp cq reg reg' bl bl' nr pr qr tail ev ev'
  have sx := gap_side h b ag fam cp reg gf bl ev nr ri pr sl az sk lk kq vu dx ux
  have sy := gap_side h b ag fam cq reg' gg bl' ev' nr rn qr sk kz sk lk kq vv dy uy
  exact Stab.multiplicities h b ag fam.1 pk pow sx sy

end ZF.Estimate
