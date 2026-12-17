import ZF.Tangled
import ZF.GraphBuild

/-!
# Identifying graph indices with syntax indices

The graph is built on the model's finite ordinals. Formula labels use
nested pair codes. This theorem identifies both orders and their successor
maps, without assuming that either coincides with the external naturals.
-/
namespace ZF.Code.Ranks
open Stage
variable {M : Type} (s : Str M)

def Step (_ x y : M) := y = su s x
def Rec (f : M) := Iterates s s.zero (Step s) f
def Regular (b f n : M) :=
  ∀ x, Graph s f n x → (store s b).num x ∧
    (∀ m, Num s m → Graph s f m x → m = n) ∧
    (∀ i a, Num s i → s.mem i n → Graph s f i a → Earlier s b a x)

def Iso (b f : M) :=
  Rec s f ∧
  (∀ n x, Num s n → Graph s f n x → (store s b).num x) ∧
  (∀ x, (store s b).num x → ∃ n, Num s n ∧ Graph s f n x) ∧
  (∀ i j x y, Num s i → Num s j → Graph s f i x → Graph s f j y →
     (i = j ↔ x = y) ∧ (s.mem i j ↔ Earlier s b x y))

def Correspondence := ∀ H b, TreeRec.Good s H → Canonical s H b → ∃ f, Iso s b f

def stepQ : Relation 3 (fun {_} r v => Step r (v 0) (v 1) (v 2)) := by reify_fo

variable {s} {f b H n i j x y : M}

theorem recurse (h : Models s) : ∃ f, Rec s f :=
  iterate h s.zero stepQ (fun _ => s.zero) (fun _ _ x =>
    ⟨su s x,rfl,fun _ e => e⟩)

theorem regular (h : Models s) (sy : Syntax s (store s b) H) (it : Rec s f)
    (n : M) (nn : Num s n) : Regular s b f n := by
  obtain ⟨N,hn⟩ := numbers h
  obtain ⟨P,hp⟩ : ∃ P, ∀ j, s.mem j P ↔ s.mem j N ∧ Regular s b f j := by
    separate_fo h
  have z : Regular s b f s.zero := by
    intro x hx
    obtain rfl := (it.2.2.1 x).mp hx
    refine ⟨Shift.nz sy,?_,fun i _ _ hi => (h.empty i hi).elim⟩
    intro m nm eq
    rcases Ray.splitNum h nm with rfl|⟨k,nk,sc⟩
    · rfl
    obtain ⟨v,hv⟩ := it.2.1 k nk
    have bad := (it.2.2.2 _ _ _ _ nk sc ((hv v).mpr rfl)).mp eq
    exact (h.pair_ne_zero _ _ (Eq.symm bad)).elim
  have ind : Ind s P := by
    refine ⟨(hp _).mpr ⟨(hn _).mpr (numZero s),z⟩,?_⟩
    intro k hk
    obtain ⟨nk,rk⟩ := (hp k).mp hk
    have kn := (hn k).mp nk
    obtain ⟨l,sc⟩ := h.adjoin k k
    refine ⟨l,(hp l).mpr ⟨(hn _).mpr (succNum h kn sc),?_⟩,sc⟩
    intro v hv
    obtain ⟨w,hw⟩ := it.2.1 k kn
    have kw := (hw w).mpr rfl
    have e : v = su s w := (it.2.2.2 _ _ _ _ kn sc kw).mp hv
    subst v
    obtain ⟨nw,inj,lt⟩ := rk _ kw
    refine ⟨Shift.ns sy nw,?_,?_⟩
    · intro m nm hm
      rcases Ray.splitNum h nm with rfl|⟨p,np,sp⟩
      · exact (h.pair_ne_zero _ _ ((it.2.2.1 _).mp hm)).elim
      obtain ⟨a,ha⟩ := it.2.1 p np
      have pa := (ha a).mpr rfl
      have eq : su s w = su s a := (it.2.2.2 _ _ _ _ np sp pa).mp hm
      obtain rfl := (h.pair_inj.mp eq).1
      obtain rfl := inj _ np pa
      exact succEq h sp sc
    · intro i a ni il ia A start next
      rcases (sc i).mp il with ik|rfl
      · exact next _ nw (lt i a ni ik ia A start next)
      · obtain rfl := (hw _).mp ia
        exact start
  exact ((hp n).mp (nn P ind)).2

theorem surjective (h : Models s) (sy : Syntax s (store s b) H) (ni : Shift.NumInd s (store s b))
    (it : Rec s f) (x : M) (nx : (store s b).num x) : ∃ n, Num s n ∧ Graph s f n x := by
  obtain ⟨P,hp⟩ : ∃ P, ∀ z, s.mem z P ↔ s.mem z H ∧ ∃ n, Num s n ∧ Graph s f n z := by
    separate_fo h
  have z : s.mem (o s) P :=
    (hp _).mpr ⟨sy.2.2.2.2.1 _ (Shift.nz sy),s.zero,numZero s,(it.2.2.1 _).mpr rfl⟩
  suffices s.mem x P from ((hp _).mp this).2
  apply ni P z _ x nx
  intro y ny hy
  obtain ⟨_,i,ih,iy⟩ := (hp y).mp hy
  obtain ⟨j,sj⟩ := h.adjoin i i
  exact (hp _).mpr ⟨sy.2.2.2.2.1 _ (Shift.ns sy ny),j,succNum h ih sj,
    (it.2.2.2 _ _ _ _ ih sj iy).mpr rfl⟩

theorem reflect_lt (h : Models s) (sy : Syntax s (store s b) H) (it : Rec s f)
    (ni : Num s i) (nj : Num s j) (ix : Graph s f i x) (jy : Graph s f j y)
    (lt : Earlier s b x y) : s.mem i j := by
  obtain ⟨P,hp⟩ : ∃ P, ∀ z, s.mem z P ↔ s.mem z H ∧
      ∃ n, Num s n ∧ s.mem i n ∧ Graph s f n z := by separate_fo h
  obtain ⟨k,sk⟩ := h.adjoin i i
  have z : s.mem (su s x) P := (hp _).mpr
    ⟨sy.2.2.2.2.1 _ (Shift.ns sy (regular h sy it _ ni _ ix).1),k,succNum h ni sk,
      succMem sk,(it.2.2.2 _ _ _ _ ni sk ix).mpr rfl⟩
  have py : s.mem y P := by
    apply lt P z
    intro a na pa
    obtain ⟨_,m,nm,im,ma⟩ := (hp _).mp pa
    obtain ⟨l,sl⟩ := h.adjoin m m
    exact (hp _).mpr ⟨sy.2.2.2.2.1 _ (Shift.ns sy na),l,succNum h nm sl,
      (sl i).mpr (.inl im),(it.2.2.2 _ _ _ _ nm sl ma).mpr rfl⟩
  obtain ⟨_,m,nm,im,my⟩ := (hp _).mp py
  exact (regular h sy it _ nj _ jy).2.1 m nm my ▸ im

theorem iso (h : Models s) (sy : Syntax s (store s b) H)
    (ni : Shift.NumInd s (store s b)) : ∃ f, Iso s b f := by
  obtain ⟨f,it⟩ := recurse h
  refine ⟨f,it,fun _ _ nn e => (regular h sy it _ nn _ e).1,surjective h sy ni it,?_⟩
  intro i j x y hi hj ix jy
  obtain ⟨_,inj,lt⟩ := regular h sy it _ hj _ jy
  refine ⟨⟨?_,?_⟩,fun ij => lt _ _ hi ij ix,reflect_lt h sy it hi hj ix jy⟩
  · rintro rfl
    obtain ⟨a,ha⟩ := it.2.1 _ hi
    exact ((ha _).mp ix).trans ((ha _).mp jy).symm
  · rintro rfl
    exact inj _ hi ix

set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
def sentence : Sentence Correspondence := by reify_fo
theorem closed : sentence.form.Closed := by check_fo_closed

theorem pure_correspondence : Proves PureZFC (purify sentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro U _ r hr v
  apply (sentence.correct r v).mpr
  intro H b good can
  obtain ⟨sy,ni,_⟩ := canonicalFacts hr good can
  exact iso hr sy ni

end ZF.Code.Ranks
