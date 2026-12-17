import ZF.TowerAction
import ZF.TheoryPure
import ZF.QuoteClosed

/-!
# The full supported-power tower in pure first-order ZFC

A single set function on the model's own ω collects every carrier together
with its permutation table. All the equations below hold uniformly,
including in structures whose naturals are externally nonstandard.
-/
namespace ZF.Tower
open Stage
variable {M : Type} (s : Str M)

/-- Iteration uses a total operation. The second disjunct is unreachable
from a well-formed initial pair. -/
def Step (G S _i p q : M) :=
  (∃ X A Y B, p = s.pair X A ∧ q = s.pair Y B ∧ Next s G S X A Y B) ∨
  ((¬ ∃ X A, p = s.pair X A) ∧ q = s.zero)

def value (f i X A : M) := Graph s f i (s.pair X A)

def Rank (G S X A f n : M) :=
  ∃ Y B, value s f n Y B ∧ Action s G S Y B ∧
    (n ≠ s.zero ∨ Fixed s G S X A → Fixed s G S Y B) ∧
    (∀ g j, s.mem g G → s.mem j G → Inverse s X A g j → Inverse s Y B g j) ∧
    (∀ g j k, s.mem g G → s.mem j G → s.mem k G →
       Product s X A g j k → Product s Y B g j k)

def Sequence (G S X A f : M) :=
  Iterates s (s.pair X A) (Step s G S) f ∧
  (∀ n, Num s n → Rank s G S X A f n) ∧
  (∀ n m U C V D, Num s n → Succ s n m → value s f n U C → value s f m V D →
    Next s G S U C V D ∧
    ∀ g u v, s.mem g G → s.mem u V → s.mem v V →
      (act s D g u v ↔ ∀ y, s.mem y v ↔ s.mem y U ∧ ∃ x, s.mem x u ∧ act s C g x y))

def spec : Prop := ∀ G S X A, Action s G S X A → ∃ f, Sequence s G S X A f

def stepQ : Relation 5 (fun {_} t v => Step t (v 3) (v 4) (v 0) (v 1) (v 2)) :=
  by reify_fo

variable {s} {G S X A Y B n m f : M}

theorem stepPair (h : Models s) {q : M} :
    Step s G S n (s.pair X A) q ↔ ∃ Y B, q = s.pair Y B ∧ Next s G S X A Y B := by
  constructor
  · rintro (⟨U,C,Y,B,e,e',nx⟩|⟨nb,_⟩)
    · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
      exact ⟨Y,B,e',nx⟩
    · exact (nb ⟨X,A,rfl⟩).elim
  · rintro ⟨Y,B,e,nx⟩
    exact .inl ⟨X,A,Y,B,rfl,e,nx⟩

theorem stepTotal (h : Models s) (G S n p : M) : ∃! q, Step s G S n p q := by
  by_cases ep : ∃ X A, p = s.pair X A
  · obtain ⟨X,A,rfl⟩ := ep
    obtain ⟨Y,B,nx⟩ := successor h G S X A
    refine ⟨s.pair Y B,(stepPair h).mpr ⟨Y,B,rfl,nx⟩,?_⟩
    intro q hq
    obtain ⟨U,C,rfl,hc⟩ := (stepPair h).mp hq
    obtain ⟨rfl,rfl⟩ := next_unique h nx hc
    rfl
  · refine ⟨s.zero,.inr ⟨ep,rfl⟩,?_⟩
    rintro q (⟨X,A,_,_,e,_⟩|⟨_,e⟩)
    · exact (ep ⟨X,A,e⟩).elim
    · exact e

theorem succession (h : Models s) (it : Iterates s (s.pair X A) (Step s G S) f)
    (hn : Num s n) (hm : Succ s n m) {U C V D : M}
    (vu : value s f n U C) (vv : value s f m V D) : Next s G S U C V D := by
  obtain ⟨V',D',e,nx⟩ := (stepPair h).mp ((it.2.2.2 n m _ _ hn hm vu).mp vv)
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  exact nx

theorem nextRank (h : Models s) (it : Iterates s (s.pair X A) (Step s G S) f)
    (hn : Num s n) (hm : Succ s n m) (rn : Rank s G S X A f n) :
    Rank s G S X A f m := by
  obtain ⟨U,C,vu,ac,_,invs,prod⟩ := rn
  obtain ⟨V,D,nx⟩ := successor h G S U C
  have vv : value s f m V D := (it.2.2.2 _ _ _ _ hn hm vu).mpr
    ((stepPair h).mpr ⟨V,D,rfl,nx⟩)
  exact ⟨V,D,vv,liftAction h ac nx,fun _ => liftFixed h nx,
    fun g j hg hj inv => liftInverse h nx hg hj (invs g j hg hj inv),
    fun g j k hg hj hk hp => liftProduct h ac nx hg hj hk (prod g j k hg hj hk hp)⟩

theorem ranks (h : Models s) (a : Action s G S X A)
    (it : Iterates s (s.pair X A) (Step s G S) f) :
    ∀ n, Num s n → Rank s G S X A f n := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨P,hP⟩ : ∃ P, ∀ n, s.mem n P ↔ s.mem n N ∧ Rank s G S X A f n := by
    separate_fo h
  have z : Rank s G S X A f s.zero := by
    refine ⟨X,A,(it.2.2.1 _).mpr rfl,a,?_,fun _ _ _ _ p => p,fun _ _ _ _ _ _ p => p⟩
    exact fun hz => hz.resolve_left (fun eq => eq rfl)
  have inductiveP : Ind s P := by
    refine ⟨(hP _).mpr ⟨(hN _).mpr (numZero s),z⟩,?_⟩
    intro i hi
    obtain ⟨ni,ri⟩ := (hP i).mp hi
    have hn := (hN i).mp ni
    obtain ⟨j,hj⟩ := h.adjoin i i
    exact ⟨j,(hP _).mpr ⟨(hN _).mpr (succNum h hn hj),nextRank h it hn hj ri⟩,hj⟩
  exact fun i ni => ((hP i).mp (ni P inductiveP)).2

theorem build (h : Models s) (G S X A : M) (a : Action s G S X A) :
    ∃ f, Sequence s G S X A f := by
  let v : Nat → M := fun i => if i = 3 then G else S
  obtain ⟨f,it⟩ : ∃ f, Iterates s (s.pair X A) (Step s G S) f := by
    exact iterate h (s.pair X A) stepQ v (fun i _ p => stepTotal h G S i p)
  refine ⟨f,it,ranks h a it,?_⟩
  intro n m U C V D hn hm vu vv
  have nx := succession h it hn hm vu vv
  obtain ⟨U',C',vu',au,_⟩ := ranks h a it n hn
  obtain ⟨p,hp⟩ := it.2.1 n hn
  have e : s.pair U C = s.pair U' C' := ((hp _).mp vu).trans ((hp _).mp vu').symm
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  refine ⟨nx,?_⟩
  intro g u w hg hu hw
  exact (transfer h nx.2 hg hu hw).trans
    (direct (au.1 _ hg) ((nx.1 _).mp hu).1 ((nx.1 _).mp hw).1)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def sentence : Sentence spec := by reify_fo
theorem closed : sentence.form.Closed := by check_fo_closed
theorem zfc_tower : Proves ZFC sentence.form := by
  apply complete
  intro M _ s h v
  exact (sentence.correct s v).mpr (build h)

theorem pure_tower : Proves PureZFC (purify sentence.form) :=
  (pure_iff _).mpr zfc_tower

theorem pure_closed : (purify sentence.form).Closed := purify_closed closed

end ZF.Tower
