import ZF.StreamNear

/-!
# Internally choosing the cut of a selection

For each natural n there is a continuous map on increasing selections
that intertwines the one-sided and two-sided shifts up to n entries of
past and exactly on the future. The existence statement itself is the
induction formula. Thus neither external iteration on internal numbers
nor arithmetic on radii is needed.
-/
namespace ZF.Stream
open Stage Ramsey TreeRec Ultra
variable {M : Type} (s : Str M)

def Cut (N n Q : M) :=
  (∀ f, Tuple s N N f → ∃ x, Point s N x ∧ ∀ y, Graph s Q f y ↔ y = x) ∧
  (∀ r, Num s r → ∃ t, Num s t ∧
    ∀ f g x y, Tuple s N N f → Tuple s N N g → Graph s Q f x → Graph s Q g y →
      Prefix s t f g → Near s r x y) ∧
  (∀ f g x y z, Tuple s N N f → Tuple s N N g → Follows s N f g →
    Graph s Q f x → Graph s Q g y → Point s N z → Step s N x z → Coupled s n z y)

def Advance (N Q R : M) :=
  ∀ f y, Tuple s N N f →
    (Graph s R f y ↔ Point s N y ∧ ∃ x, Graph s Q f x ∧ Step s N x y)

variable {s} {N n m I Q R D f g x y z : M}

theorem Cut.point (cut : Cut s N n Q) (tf : Tuple s N N f) (e : Graph s Q f x) :
    Point s N x := by
  obtain ⟨a,ta,ha⟩ := cut.1 _ tf
  exact ((ha _).mp e).symm ▸ ta

theorem Cut.unique (cut : Cut s N n Q) (tf : Tuple s N N f)
    (ex : Graph s Q f x) (ey : Graph s Q f y) : x = y := by
  obtain ⟨_,_,ha⟩ := cut.1 _ tf
  exact ((ha _).mp ex).trans ((ha _).mp ey).symm

theorem cut_zero (h : Models s) (idx : Index s N I) (sel : Selections s N D) :
    ∃ Q, Cut s N s.zero Q := by
  obtain ⟨B,hB⟩ := pairBox h D I
  obtain ⟨Q,hQ⟩ : ∃ Q, ∀ a, s.mem a Q ↔ s.mem a B ∧
      ∃ f, a = s.pair f (s.pair f f) := by separate_fo h
  have spec (f x) (tf : Tuple s N N f) : Graph s Q f x ↔ x = s.pair f f := by
    constructor
    · intro e
      obtain ⟨_,g,eq⟩ := (hQ _).mp e
      obtain ⟨rfl,eq'⟩ := h.pair_inj.mp eq
      exact eq'
    · rintro rfl
      exact (hQ _).mpr ⟨hB _ _ ((sel _).mpr tf)
        ((idx _).mpr ⟨f,f,rfl,seq_of_tuple tf,tf⟩),f,rfl⟩
  refine ⟨Q,?_,?_,?_⟩
  · exact fun f tf => ⟨_,⟨f,f,rfl,seq_of_tuple tf,tf⟩,fun x => spec f x tf⟩
  · intro r nr
    refine ⟨r,nr,fun f g x y tf tg ex ey pf => ?_⟩
    exact ⟨f,f,g,g,(spec _ _ tf).mp ex,(spec _ _ tg).mp ey,pf,pf⟩
  · intro f g x y z tf tg fg ex ey tz xz
    obtain rfl := (spec _ _ tf).mp ex
    obtain rfl := (spec _ _ tg).mp ey
    obtain ⟨p,u,rfl,_,tu⟩ := tz
    obtain ⟨_,_,_,_,fu⟩ := Step.read h xz
    have eq := Seq.tail_unique h (seq_of_tuple tu) (seq_of_tuple tg) fu fg
    exact ⟨p,g,g,h.pair_inj.mpr ⟨rfl,eq⟩,rfl,fun i _ hi => (h.empty i hi).elim⟩

theorem advance (h : Models s) (idx : Index s N I) (sel : Selections s N D) (Q : M) :
    ∃ R, Advance s N Q R := by
  obtain ⟨B,hB⟩ := pairBox h D I
  obtain ⟨R,hR⟩ : ∃ R, ∀ z, s.mem z R ↔ s.mem z B ∧
      ∃ f y, z = s.pair f y ∧ Point s N y ∧ ∃ x, Graph s Q f x ∧ Step s N x y := by
    separate_fo h
  refine ⟨R,fun f y tf => ⟨?_,?_⟩⟩
  · intro e
    obtain ⟨_,g,b,eq,rest⟩ := (hR _).mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact rest
  · intro rest
    exact (hR _).mpr ⟨hB _ _ ((sel _).mpr tf) ((idx _).mpr rest.1),f,y,rfl,rest⟩

theorem cut_step (h : Models s) (onat : Omega s N) (nn : Num s n) (sn : Succ s n m)
    (cut : Cut s N n Q) (adv : Advance s N Q R) : Cut s N m R := by
  refine ⟨?_,?_,?_⟩
  · intro f tf
    obtain ⟨x,tx,e⟩ := cut.1 f tf
    obtain ⟨y,ty,xy⟩ := Step.total h onat tx
    refine ⟨y,ty,fun z => (adv _ _ tf).trans ⟨?_,?_⟩⟩
    · rintro ⟨tz,w,ew,wz⟩
      have eq := (e w).mp ew
      subst w
      exact Step.unique h onat tx tz ty wz xy
    · rintro rfl
      exact ⟨ty,x,(e x).mpr rfl,xy⟩
  · intro r nr
    obtain ⟨k,sk⟩ := h.adjoin r r
    obtain ⟨t,nt,loc⟩ := cut.2.1 k (succNum h nr sk)
    refine ⟨t,nt,fun f g x y tf tg ex ey pf => ?_⟩
    obtain ⟨tx,a,ea,ax⟩ := (adv _ _ tf).mp ex
    obtain ⟨ty,b,eb,by'⟩ := (adv _ _ tg).mp ey
    exact step_local h onat nr sk (Cut.point cut tf ea) (Cut.point cut tg eb) tx ty
      (loc _ _ _ _ tf tg ea eb pf) ax by'
  · intro f g x y z tf tg fg ex ey tz xz
    obtain ⟨tx,a,ea,ax⟩ := (adv _ _ tf).mp ex
    obtain ⟨ty,b,eb,by'⟩ := (adv _ _ tg).mp ey
    have cp := cut.2.2 _ _ _ _ _ tf tg fg ea eb tx ax
    exact synchronize h onat nn sn tx tz ty cp xz by'

theorem cut_exists (h : Models s) (onat : Omega s N) (idx : Index s N I) (nn : Num s n) :
    ∃ Q, Cut s N n Q := by
  obtain ⟨D,sel⟩ := selections h N
  obtain ⟨A,hA⟩ : ∃ A, ∀ n, s.mem n A ↔ s.mem n N ∧ ∃ Q, Cut s N n Q := by separate_fo h
  have ind : Ind s A := by
    refine ⟨(hA _).mpr ⟨(onat _).mpr (numZero s),cut_zero h idx sel⟩,?_⟩
    intro i hi
    obtain ⟨ni,Q,cut⟩ := (hA _).mp hi
    obtain ⟨j,sj⟩ := h.adjoin i i
    obtain ⟨R,adv⟩ := advance h idx sel Q
    have numi := (onat _).mp ni
    exact ⟨j,(hA _).mpr ⟨(onat _).mpr (succNum h numi sj),R,
      cut_step h onat numi sj cut adv⟩,sj⟩
  exact ((hA _).mp (nn A ind)).2

end ZF.Stream
