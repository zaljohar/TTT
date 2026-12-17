import ZF.RadiusAction
import ZF.CountRecord

/-!
# Restricting arbitrary finite supports to the exact ball

The induction is by internal separation on ω. Its step extends a partial
graph map on F ∪ T separately for each element under consideration.
-/
namespace ZF.Ray
open Stage
variable {M : Type} {s : Str M}
  {N L C D J W E G A S X Y B Z K f H n m U V F T g : M}

theorem mergeFix (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (t : Tail s W U) (w : Widen s W n U V)
    (ff : Tower.Fin s W F) (ft : Tower.Fin s W T) (st : Tower.Sub s T U)
    (hg : s.mem g G) (fx : ∀ x, s.mem x F → s.mem x V → Graph s g x x) :
    ∃ j, s.mem j G ∧ Fixes s j F ∧ ∀ x y, s.mem x T → Graph s g x y → Graph s j x y := by
  obtain ⟨e,he,idw⟩ := identityAuto h ag
  have recd : SameRecord s E F T e g := by
    intro x y u v hx hy ex gx
    have ga := (ag.1 _).mp hg
    have xv : s.mem v U := (t.inv h b ag).2 _ _ _ hg (st x hx)
      (ga.entry h gx).2.1 ((ag.2 _ _ _).mpr ⟨hg,gx⟩)
    have ux := (((ag.1 _).mp he).2.2.2 _ _ _ _ ex (idw x (ft.1 _ hx))).1.mp rfl
    subst u
    by_cases yv : s.mem y V
    · exact ga.2.2.2 _ _ _ _ gx (fx y hy yv)
    · have far (z) (hz : s.mem z U) : z ≠ y ∧ ¬Edge s E z y :=
        ⟨fun e => yv (e ▸ w.sub h b t z hz),
          fun ed => yv (w.neighbour h b t hz (ff.1 _ hy) ed)⟩
      exact ⟨iff_of_false (far _ (st _ hx)).1 (far _ xv).1,
        iff_of_false (far _ (st _ hx)).2 (far _ xv).2⟩
  obtain ⟨j,hj,fix,mt⟩ := match_record h ag (finiteExtension h b ag)
    (fun _ _ => edge_symm h b.edges) ff ft he hg recd
  exact ⟨j,hj,fix,fun x y hx => mt x x y hx (idw x (ft.1 _ hx))⟩

theorem trimStep (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (t : Tail s W U) (w : Widen s W n U V)
    (ac : Tower.Action s G S Y B) (loc : Local s G W U Y B)
    (eq : Agreeing s G W Y B) (nx : Tower.Next s G S Y B Z K) : Trim s G W V Z K := by
  intro u F hu ff holds g hg fix
  apply (Tower.transfer h nx.2 hg hu hu).mpr
  intro x y hx hy gx
  obtain ⟨T,ft,st,xt⟩ := loc _ hx
  obtain ⟨j,hj,fj,gj⟩ := mergeFix h b ag t w ff ft st hg fix
  obtain ⟨z,hz,jx⟩ := (ac.1 _ hj).1 _ hx
  obtain rfl := eq _ _ _ _ _ _ hx ft xt hg hj gj gx jx hy hz
  exact (Tower.transfer h nx.2 hj hu hu).mp (holds _ hj fj) _ _ hx hy jx

theorem trim (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (ss : Tower.Supports s G W A S)
    (t : Tail s W X) (sf : Tower.Sequence s G S X A f) (a : Balls s W X H)
    (nn : Num s n) (hu : Graph s H n U) (vy : Tower.value s f n Y B) :
    Trim s G W U Y B := by
  obtain ⟨R,hR⟩ : ∃ R, ∀ i, s.mem i R ↔ s.mem i N ∧
      ∃ V Z K, Graph s H i V ∧ Tower.value s f i Z K ∧ Trim s G W V Z K := by separate_fo h
  suffices s.mem n R by
    obtain ⟨_,V,Z,K,hv,vz,tr⟩ := (hR _).mp this
    obtain ⟨rfl,rfl⟩ := Orbit.eqValue h sf nn vy vz
    obtain ⟨p,hp⟩ := a.2.1 _ nn
    obtain rfl := ((hp _).mp hu).trans ((hp _).mp hv).symm
    exact tr
  apply nn
  refine ⟨(hR _).mpr ⟨(b.omega _).mpr (numZero s),X,X,A,(a.2.2.1 _).mpr rfl,
    (sf.1.2.2.1 _).mpr rfl,?_⟩,?_⟩
  · intro x F hx ff xf g hg fix
    have xF := rigid h b ag F x ff (t.1 _ hx)
      (fun j hj fj => ((ag.2 _ _ _).mp (xf _ hj fj)).2)
    exact (ag.2 _ _ _).mpr ⟨hg,fix _ xF hx⟩
  · intro i hi
    obtain ⟨im,P,Q,R',gp,vq,tr⟩ := (hR _).mp hi
    have ni := (b.omega _).mp im
    obtain ⟨j,sj⟩ := h.adjoin i i
    have nj := succNum h ni sj
    obtain ⟨P',hp'⟩ := a.2.1 _ nj
    have gp' := (hp' _).mpr rfl
    obtain ⟨Q',B',vq',_⟩ := sf.2.1 _ nj
    have w := (a.2.2.2 _ _ _ _ ni sj gp).mp gp'
    obtain ⟨ac,fx⟩ := rankFacts h ss t sf ni vq
    have nx := Tower.succession h sf.1 ni sj vq vq'
    exact ⟨j,(hR _).mpr ⟨(b.omega _).mpr nj,P',Q',B',gp',vq',
      trimStep h b ag (a.tail h b t ni gp) w ac (tr.localize h ag ss fx)
        (agreeing h ag t sf ni vq) nx⟩,sj⟩

theorem localize (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (ss : Tower.Supports s G W A S)
    (t : Tail s W X) (sf : Tower.Sequence s G S X A f) (a : Balls s W X H)
    (nn : Num s n) (hu : Graph s H n U) (vy : Tower.value s f n Y B) :
    Local s G W U Y B :=
  (trim h b ag ss t sf a nn hu vy).localize h ag ss (rankFacts h ss t sf nn vy).2

def LocalSpec (s : Str M) :=
  ∀ N L C D J W E G A S X f, Built s N L C D J W E → Automorphisms s W E G A →
    Tower.Supports s G W A S → Tail s W X → Tower.Sequence s G S X A f →
    ∃ H, Balls s W X H ∧ ∀ n U Y B, Num s n → Graph s H n U → Tower.value s f n Y B →
      Tail s W U ∧ Trim s G W U Y B ∧ Local s G W U Y B

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def localSentence : Sentence LocalSpec := by reify_fo
theorem pure_local_closed : (purify localSentence.form).Closed := by
  apply purify_closed
  check_fo_closed

theorem pure_local : Proves PureZFC (purify localSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro M _ r h v
  apply (localSentence.correct _ _).mpr
  intro N L C D J W E G A S X f b ag ss t sf
  obtain ⟨H,a⟩ := balls h W X
  exact ⟨H,a,fun _ _ _ _ nn hu vy => ⟨a.tail h b t nn hu,trim h b ag ss t sf a nn hu vy,
    localize h b ag ss t sf a nn hu vy⟩⟩

end ZF.Ray
