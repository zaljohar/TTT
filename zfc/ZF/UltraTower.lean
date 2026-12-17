import ZF.RecursionBase

/-!
An internal maximality argument on a set K of sets, ordered by inclusion.
Choice selects a strict extension at each nonmaximal point. Assuming
there is no maximal point, take the least subfamily containing the
bottom and closed under these choices and unions of nonempty chains.
Separation is used only for object-language predicates.
-/
namespace ZF.Ultra
open TreeRec
variable {M : Type} (s : Str M)

def Inh (C : M) := ∃ x, s.mem x C
def Chain (C : M) :=
  ∀ x y, s.mem x C → s.mem y C → Sub s x y ∨ Sub s y x
def Join (C u : M) := ∀ z, s.mem z u ↔ ∃ a, s.mem a C ∧ s.mem z a

def ClosedUnderUnions (K : M) :=
  ∀ C u, Sub s C K → Inh s C → Chain s C → Join s C u → s.mem u K
def Bottom (K b : M) := s.mem b K ∧ ∀ x, s.mem x K → Sub s b x
def Strict (x y : M) := Sub s x y ∧ ¬ Sub s y x
def Maximal (K a : M) := s.mem a K ∧ ∀ x, s.mem x K → Sub s a x → Sub s x a

def Candidates (K a D : M) :=
  ∀ z, s.mem z D ↔ s.mem z K ∧ Strict s a z

def Step (K c x y : M) :=
  ∃ D, Candidates s K x D ∧ s.mem (s.pair D y) c

def Selector (K c : M) :=
  ∀ x, s.mem x K → ∃ y, s.mem y K ∧ Strict s x y ∧ ∀ z, Step s K c x z ↔ z = y

def Tower (K b c T : M) :=
  s.mem b T ∧
  (∀ x y, s.mem x T → Step s K c x y → s.mem y T) ∧ ClosedUnderUnions s T

def Least (K b c T : M) :=
  Sub s T K ∧ Tower s K b c T ∧ ∀ D, Tower s K b c D → Sub s T D

def Extreme (K c T x : M) :=
  ∀ y z, s.mem y T → Strict s y x → Step s K c y z → Sub s z x

variable {s} {K c T b x y z u C : M}

theorem sub_refl (s : Str M) (x : M) : Sub s x x := fun _ => id

theorem trans {x y z : M} (a : Sub s x y) (b : Sub s y z) : Sub s x z :=
  fun _ hx => b _ (a _ hx)

theorem le_union (hj : Join s C u) (hx : s.mem x C) : Sub s x u :=
  fun _ hz => (hj _).mpr ⟨x,hx,hz⟩

theorem union_le (hj : Join s C u) (h : ∀ x, s.mem x C → Sub s x y) :
    Sub s u y := by
  intro a ha
  obtain ⟨x,hx,he⟩ := (hj _).mp ha
  exact h x hx _ he

theorem selector (h : Models s) (hn : ¬ ∃ a, Maximal s K a) :
    ∃ c, Selector s K c := by
  obtain ⟨P,hP⟩ := h.power K
  obtain ⟨f,hf⟩ := h.choice P
  refine ⟨f,fun a ha => ?_⟩
  obtain ⟨D,hD⟩ : ∃ D, Candidates s K a D := by separate_fo h
  have hmem := (hP D).mpr (fun z hz => ((hD _).mp hz).1)
  have hi : Inh s D := by
    by_contra he
    apply hn
    refine ⟨a,ha,fun z hz ha' => ?_⟩
    by_contra hz'
    exact he ⟨z,(hD _).mpr ⟨hz,ha',hz'⟩⟩
  obtain ⟨y,hy,uniq⟩ := hf D hmem hi
  obtain ⟨hk,hs⟩ := (hD _).mp hy
  refine ⟨y,hk,hs,fun z => ⟨?_,fun hz => ⟨D,hD,(uniq _).mpr hz⟩⟩⟩
  rintro ⟨B,hB,hbz⟩
  have e : B = D := h.ext fun w => (hB w).trans (hD w).symm
  exact (uniq z).mp (e ▸ hbz)

theorem Selector.next (hc : Selector s K c) (hx : s.mem x K) :
    ∃ y, Step s K c x y := by
  obtain ⟨a,_,_,e⟩ := hc x hx
  exact ⟨a,(e a).mpr rfl⟩

theorem Selector.facts (hc : Selector s K c) (hx : s.mem x K) (he : Step s K c x y) :
    s.mem y K ∧ Strict s x y ∧ ∀ z, Step s K c x z → z = y := by
  obtain ⟨a,ha,hs,e⟩ := hc x hx
  have he' := (e y).mp he
  subst y
  exact ⟨ha,hs,fun z => (e z).mp⟩

theorem least (h : Models s) (hK : ClosedUnderUnions s K) (hb : Bottom s K b)
    (hc : Selector s K c) : ∃ T, Least s K b c T := by
  obtain ⟨L,hL⟩ : ∃ L, ∀ a, s.mem a L ↔ s.mem a K ∧
      (∀ D, Tower s K b c D → s.mem a D) := by separate_fo h
  have sub : Sub s L K := fun _ ha => ((hL _).mp ha).1
  have minL (D) (hd : Tower s K b c D) : Sub s L D :=
    fun _ ha => ((hL _).mp ha).2 D hd
  refine ⟨L,sub,⟨(hL b).mpr ⟨hb.1,fun _ h' => h'.1⟩,?_,?_⟩,minL⟩
  · intro x y hx he
    exact (hL y).mpr ⟨(hc.facts (sub _ hx) he).1,
      fun D hd => hd.2.1 _ _ (minL _ hd _ hx) he⟩
  · intro C u hl hi ch hj
    exact (hL u).mpr ⟨hK _ _ (trans hl sub) hi ch hj,
      fun D hd => hd.2.2 C u (trans hl (minL D hd)) hi ch hj⟩

/-- The tower cannot have a point strictly between an extreme point and
its chosen successor. Every tower element lies on one of the two sides. -/
theorem sides (h : Models s) (hb : Bottom s K b) (hc : Selector s K c)
    (hl : Least s K b c T) (hx : s.mem x T) (he : Extreme s K c T x)
    (hs : Step s K c x y) (z : M) (hz : s.mem z T) :
    Sub s z x ∨ Sub s y z := by
  obtain ⟨D,hd⟩ : ∃ D, ∀ w, s.mem w D ↔ s.mem w T ∧ (Sub s w x ∨ Sub s y w) := by
    separate_fo h
  have st : Sub s D T := fun _ ha => ((hd _).mp ha).1
  have ht : Tower s K b c D := by
    refine ⟨(hd b).mpr ⟨hl.2.1.1,.inl (hb.2 x (hl.1 _ hx))⟩,?_,?_⟩
    · intro u v hu hv
      have hut := st _ hu
      refine (hd _).mpr ⟨hl.2.1.2.1 u v hut hv,?_⟩
      rcases ((hd _).mp hu).2 with hux | hyu
      · by_cases hxu : Sub s x u
        · have eq : u = x := h.ext fun a => ⟨hux a,hxu a⟩
          subst u
          have e := (hc.facts (hl.1 x hx) hs).2.2 v hv
          exact .inr (e.symm ▸ sub_refl s y)
        · exact .inl (he u v hut ⟨hux,hxu⟩ hv)
      · exact .inr (trans hyu (hc.facts (hl.1 _ hut) hv).2.1.1)
    · intro C u sub hi ch j
      refine (hd u).mpr ⟨hl.2.1.2.2 _ _ (trans sub st) hi ch j,?_⟩
      by_cases hy : Sub s y u
      · exact .inr hy
      · apply Or.inl
        apply union_le j
        intro a ha
        exact ((hd a).mp (sub a ha)).2.resolve_right (fun hya => hy (trans hya (le_union j ha)))
  exact ((hd z).mp (hl.2.2 D ht z hz)).2

end ZF.Ultra
