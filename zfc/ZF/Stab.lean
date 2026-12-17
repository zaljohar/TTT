import ZF.StabSide
import ZF.StabPower
import ZF.CountCodes
import ZF.RadiusLocal
import ZF.CardinalSelect

/-!
# Stabilizer realization and matching for supported ranks

All inductions here range over the internal sets of the ZFC model.
A common successor ball and the indicated cardinal bounds suffice to
match two towers. The upper estimate is only on the whole orbit set.
No stabilizer matching, representative choices, or isomorphism is an
input to this theorem.
-/
namespace ZF.Stab
open Stage Tower Ray Orbit
variable {M : Type} (s : Str M)

def Admissible (G W V H : M) :=
  Subgroup s G H ∧ ∃ F, Tower.Fin s W F ∧ Tower.Sub s F V ∧ Sup s G H F

def Spectrum (G W V P C O : M) :=
  ∀ H L, ClassSet s G C O H L → Embeds s L P ∧
    ((∃ u, s.mem u L) → Admissible s G W V H) ∧
    (Admissible s G W V H → Embeds s P L)

variable {s} {N L C D J W E G A S V K P Y B O Z R T H : M}

lemma class_set (h : Models s) (G B O H : M) : ∃ Q, ClassSet s G B O H Q := by
  unfold ClassSet Fibre
  separate_fo h

lemma spectrum (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (ss : Supports s G W A S)
    (pk : Pairable s K) (pow : Pow s K P)
    (sy : Side s G W A S V K P Y B O) : Spectrum s G W V P B O := by
  obtain ⟨X,f,H,n,m,U,B',D',t,sf,a,nn,nz,sm,hv,vu,vy,du,dy,kd,op⟩ := sy
  have nm := succNum h nn sm
  have iv := t.inv h b ag
  have ru : OnRank s G W A S U B' := ⟨X,f,n,iv,sf,nn,vu⟩
  have ry : OnRank s G W A S Y B := ⟨X,f,m,iv,sf,nm,vy⟩
  have laws := Orbit.simultaneous h ag ru ry
  have ng := identity_member h ag
  intro H' Q cl
  refine ⟨embeds_trans h (Select.subset_embed h (fun _ e => ((cl _).mp e).1)) op,?_,?_⟩
  · rintro ⟨u,qu⟩
    obtain ⟨uo,sh,x,xu,sx⟩ := (cl _).mp qu
    have xy := (partition h laws.flip ng dy).1 _ uo _ xu
    obtain ⟨F,ff,fv,hold⟩ := localize h b ag ss t sf a nm hv vy _ xy
    exact ⟨subgroup ag (inherited h ry) xy sh sx,F,ff,fv,
      fun g gg fg => (sx g gg).mpr (hold g gg fg)⟩
  · rintro ⟨sg,F,ff,fv,su⟩
    obtain ⟨V',hv'⟩ := a.2.1 n nn
    have ev := (hv' V').mpr rfl
    have wd := (a.2.2.2 _ _ _ _ nn sm ev).mp hv
    have nx := succession h sf.1 nn sm vu vy
    have hc := (finitecodes h b ag ss t sf a nn ev vu).2 nz
    have ex := exact_orbit h b ag ss (inherited h ru) nx (a.tail h b t nn ev)
      wd hc sg ff fv su
    exact lower h laws ng nx du dy sg.1 ex cl pk kd pow

lemma compare_fibres {Q Q' : M} (h : Models s)
    (sy : Spectrum s G W V P B O) (sz : Spectrum s G W V P R T)
    (cy : ClassSet s G B O H Q) (cz : ClassSet s G R T H Q') : Embeds s Q Q' := by
  by_cases e : ∃ u, s.mem u Q
  · obtain ⟨up,adm,_⟩ := sy _ _ cy
    exact embeds_trans h up ((sz _ _ cz).2.2 (adm e))
  · exact Select.subset_embed h (fun u qu => (e ⟨u,qu⟩).elim)

lemma compare_spectra (h : Models s)
    (sy : Spectrum s G W V P B O) (sz : Spectrum s G W V P R T) :
    Multiplicities s G B R O T := by
  intro H _
  obtain ⟨Q,cy⟩ := class_set h G B O H
  obtain ⟨Q',cz⟩ := class_set h G R T H
  obtain ⟨p,bj⟩ := schroederBernstein h (compare_fibres h sy sz cy cz)
    (compare_fibres h sz sy cz cy)
  refine ⟨p,?_,?_,?_,?_⟩
  · intro u fu
    obtain ⟨v,hv,uv⟩ := bj.1 _ ((cy _).mpr fu)
    exact ⟨v,(cz _).mp hv,uv⟩
  · intro v fv
    obtain ⟨u,hu,uv⟩ := bj.2.1 _ ((cz _).mpr fv)
    exact ⟨u,(cy _).mp hu,uv⟩
  · exact fun _ _ _ fu fv fw => bj.2.2.1 _ _ _ ((cy _).mpr fu) ((cz _).mpr fv) ((cz _).mpr fw)
  · exact fun _ _ _ fu fw fv => bj.2.2.2 _ _ _ ((cy _).mpr fu) ((cy _).mpr fw) ((cz _).mpr fv)

theorem multiplicities (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (ss : Supports s G W A S)
    (pk : Pairable s K) (pow : ∀ z, s.mem z P ↔ Tower.Sub s z K)
    (sy : Side s G W A S V K P Y B O) (sz : Side s G W A S V K P Z R T) :
    Multiplicities s G B R O T := by
  exact compare_spectra h (spectrum h b ag ss pk pow sy) (spectrum h b ag ss pk pow sz)

lemma side_rank (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (sy : Side s G W A S V K P Y B O) :
    OnRank s G W A S Y B ∧ Classes s G Y B O := by
  obtain ⟨X,f,_,n,m,_,_,_,t,sf,_,nn,_,sm,_,_,vy,_,dy,_⟩ := sy
  exact ⟨⟨X,f,m,t.inv h b ag,sf,succNum h nn sm,vy⟩,dy⟩

theorem match_ranks (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (ss : Supports s G W A S)
    (pk : Pairable s K) (pow : Pow s K P)
    (sy : Side s G W A S V K P Y B O) (sz : Side s G W A S V K P Z R T) :
    ∃ p, Isomorphism s G Y B Z R p := by
  obtain ⟨ry,dy⟩ := side_rank h b ag sy
  obtain ⟨rz,dz⟩ := side_rank h b ag sz
  exact from_multiplicities h (Orbit.simultaneous h ag ry rz) (identity_member h ag)
    dy dz (multiplicities h b ag ss pk pow sy sz)

def Matching (s : Str M) :=
  ∀ N L C D J W E G A S V K P Y B O Z R T, Built s N L C D J W E →
    Automorphisms s W E G A → Supports s G W A S → Pairable s K → Pow s K P →
    Side s G W A S V K P Y B O → Side s G W A S V K P Z R T →
    Multiplicities s G B R O T ∧ ∃ p, Isomorphism s G Y B Z R p

set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

def sentence : Sentence Matching := by reify_fo
theorem pure_matching_closed : (purify sentence.form).Closed := by
  apply purify_closed
  check_fo_closed

theorem pure_matching : Proves PureZFC (purify sentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro M _ r h v
  apply (sentence.correct r v).mpr
  intro N L C D J W E G A S V K P Y B O Z R T b ag ss pk pow sy sz
  exact ⟨multiplicities h b ag ss pk pow sy sz,match_ranks h b ag ss pk pow sy sz⟩

end ZF.Stab
