import ZF.EstimateVisible
import ZF.CountCarrier

/-! A single induction along a profile. The variable "a" is a physical
label, while "n" is the (possibly much smaller) number of iterations.
One moves both indices back at a successor. In particular, there is no
cofinality or regularity assumption about the eventual upper bound. -/
namespace ZF.Estimate
open Stage Tower Orbit Ray Restore
variable {M : Type} (s : Str M)

def StepBound (G W A S : M) :=
  ∀ {X f H n j Y B Z B' U O O' K R V : M},
    Ray.Tail s W X → Tower.Sequence s G S X A f → Balls s W X H →
    Num s n → Succ s n j →
    Tower.value s f n Y B → Tower.value s f j Z B' → Graph s H j U →
    Classes s G Y B O → Classes s G Z B' O' → Pairable s K → Pairable s R →
    (∀ z, s.mem z R ↔ Tower.Sub s z K) → Embeds s O K →
    (∀ x c, s.mem x U → Col s x c → s.mem c V) → Embeds s V R → Embeds s O' R

def AtRank (L G P f n : M) :=
  ∀ a k m K Y B O, Num s a → Succ s k a → Graph s P a m → s.mem n m →
    Graph s L k K → value s f n Y B → Classes s G Y B O → Embeds s O K

variable {s} {N L C D J W E I P X H n G A S f R : M}

set_option maxHeartbeats 3000000 in
theorem orbit_bound (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (step : StepBound s G W A S)
    (cp : Counts s I P) (reg : Region s W P X) (sf : Tower.Sequence s G S X A f)
    (nn : Num s n) : AtRank s L G P f n := by
  obtain ⟨H,ball⟩ := balls h W X
  have tailX := regionTail h reg
  obtain ⟨T,ht⟩ : ∃ T, ∀ i, s.mem i T ↔ s.mem i N ∧ AtRank s L G P f i := by
    separate_fo h
  suffices s.mem n T from ((ht _).mp this).2
  apply nn
  refine ⟨(ht _).mpr ⟨(b.omega _).mpr (numZero s),?_⟩,?_⟩
  · intro a k m K Y B O na sk am nm kk vy cl
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp ((sf.1.2.2.1 _).mp vy)
    obtain ⟨V,vis,em⟩ := visible h b cp reg ball (numZero s) ((ball.2.2.1 _).mpr rfl)
      na sk am nm kk
    exact base_upper h b ag tailX sf cl vis em
  intro i ti
  obtain ⟨ie,ih⟩ := (ht _).mp ti
  have ni := (b.omega _).mp ie
  obtain ⟨j,sj⟩ := h.adjoin i i
  have nj := succNum h ni sj
  refine ⟨j,(ht _).mpr ⟨(b.omega _).mpr nj,?_⟩,sj⟩
  intro a k m K Z B' O' na sk am jm kk vz cl'
  obtain ⟨d,r,sd,kr,ir⟩ := decrease h cp sj na sk am jm
  have nk := numLt h na (succMem sk)
  have nd := numLt h nk (succMem sd)
  obtain ⟨Q,hq⟩ := b.powers.2.1 _ nd
  have dq := (hq _).mpr rfl
  obtain ⟨Y,B,vy,_⟩ := sf.2.1 _ ni
  obtain ⟨O,cl⟩ := classes h G Y B
  have low := ih k d r Q Y B O nk sd kr ir dq vy cl
  obtain ⟨U,hu⟩ := ball.2.1 _ nj
  have ju := (hu _).mpr rfl
  obtain ⟨V,vis,em⟩ := visible h b cp reg ball nj ju na sk am jm kk
  exact step tailX sf ball ni sj vy vz ju cl cl' (pairable_beth h b _ _ nd dq)
    (pairable_beth h b _ _ nk kk) ((b.powers.2.2.2 _ _ _ _ nd sd dq).mp kk)
    low vis em

theorem upper (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (fam : Tower.Family s G W A S R)
    (step : StepBound s G W A S) : Upper s N L W G A S R := by
  rintro I a _ T Y B O na _ _ at' nextI ⟨P,X,f,n,cp,reg,e,an,vy⟩ cl
  obtain ⟨j,sj⟩ := h.adjoin a a
  obtain ⟨m,sm⟩ := h.adjoin n n
  have jm := (cp.2.2.2 _ _ _ _ na sj an).mpr ⟨j,sj,.inl ⟨nextI j sj,sm⟩⟩
  exact orbit_bound h b ag step cp reg (sequence_of_entry h fam e) (count_num h cp na an)
    j a m T Y B O (succNum h na sj) sj jm (succMem sm) at' vy cl

theorem bounds (h : Models s) (b : Built s N L C D J W E)
    (ag : Automorphisms s W E G A) (fam : Tower.Family s G W A S R)
    (step : StepBound s G W A S) : Bounds s N W R := by
  rintro a Z B' na ⟨P,X,f,n,cp,reg,e,an,vz⟩
  have sf := sequence_of_entry h fam e
  have aa := countFull h cp (full h b.omega na) na
  obtain rfl := (profile h b.omega cp).2.2 _ _ _ an aa
  have tailX := regionTail h reg
  rcases splitNum h na with rfl|⟨k,nk,sk⟩
  · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp ((sf.1.2.2.1 _).mp vz)
    exact Select.subset_embed h tailX.1
  obtain ⟨Y,B,vy,_⟩ := sf.2.1 _ nk
  obtain ⟨O,cl⟩ := classes h G Y B
  obtain ⟨K,hk⟩ := b.powers.2.1 _ nk
  have kk := (hk _).mpr rfl
  have low := orbit_bound h b ag step cp reg sf nk n k n K Y B O na sk aa
    (succMem sk) kk vy cl
  obtain ⟨T,ht⟩ := b.powers.2.1 _ na
  have at' := (ht _).mpr rfl
  obtain ⟨H,ball⟩ := balls h W X
  exact carrier_upper h b ag fam.1 tailX sf ball nk sk vy vz cl (pairable_beth h b _ _ nk kk)
    ((b.powers.2.2.2 _ _ _ _ nk sk kk).mp at') low (beth_to_vertices h b na at')

end ZF.Estimate
