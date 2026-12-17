import ZF.TheoryNat
import ZF.AutoSep

/-!
An internal supported power set. The support parameter S is a family of
subsets of the index group G. Its intended elements are the pointwise
stabilizers of finite sets of vertices. The only closure law needed here
is that a conjugate of an allowed subgroup contains an allowed subgroup.
The action is read on G × X × X, with all arguments explicitly restricted.
-/
namespace ZF.Tower
variable {M : Type} (s : Str M)

def act (A g x y : M) : Prop := s.mem (s.pair g (s.pair x y)) A
def Sub (U X : M) : Prop := ∀ x, s.mem x U → s.mem x X
def Perm (X A g : M) : Prop :=
  (∀ x, s.mem x X → ∃ y, s.mem y X ∧ act s A g x y) ∧
  (∀ y, s.mem y X → ∃ x, s.mem x X ∧ act s A g x y) ∧
  (∀ x y z, s.mem x X → s.mem y X → s.mem z X → act s A g x y → act s A g x z → y = z) ∧
  (∀ x y z, s.mem x X → s.mem y X → s.mem z X → act s A g x z → act s A g y z → x = y)

/-- The equation h ∘ g = g ∘ k on the carrier. -/
def Conj (X A g h k : M) : Prop :=
  ∀ x y z w, s.mem x X → s.mem y X → s.mem z X → s.mem w X →
    act s A g x y → act s A h y z → act s A k x w → act s A g w z

def Inverse (X A g j : M) : Prop :=
  ∀ x y, s.mem x X → s.mem y X → (act s A g x y ↔ act s A j y x)

def Fixed (G S X A : M) : Prop :=
  ∀ x, s.mem x X → ∃ D, s.mem D S ∧ ∀ g, s.mem g G → s.mem g D → act s A g x x

def Action (G S X A : M) : Prop :=
  (∀ g, s.mem g G → Perm s X A g) ∧
  (∀ g, s.mem g G → ∃ j, s.mem j G ∧ Inverse s X A g j) ∧
  (∀ g D, s.mem g G → s.mem D S →
    ∃ F, s.mem F S ∧ ∀ h, s.mem h G → s.mem h F →
      ∃ k, s.mem k G ∧ s.mem k D ∧ Conj s X A g h k)

/-- Transport by a permutation, expressed using the inverse image criterion. -/
def Carries (X A g U V : M) : Prop :=
  ∀ x y, s.mem x X → s.mem y X → act s A g x y → (s.mem x U ↔ s.mem y V)

def Supported (G S X A U : M) : Prop :=
  Sub s U X ∧ ∃ D, s.mem D S ∧ ∀ g, s.mem g G → s.mem g D → Carries s X A g U U

def Powers (G S X A Y : M) : Prop := ∀ U, s.mem U Y ↔ Supported s G S X A U

def Lift (G X A Y B : M) : Prop :=
  ∀ t, s.mem t B ↔ ∃ g U V, t = s.pair g (s.pair U V) ∧
    s.mem g G ∧ s.mem U Y ∧ s.mem V Y ∧ Carries s X A g U V

def Next (G S X A Y B : M) : Prop := Powers s G S X A Y ∧ Lift s G X A Y B

variable {s} {G S X A Y B g U V : M}

theorem bound (h : Models s) (G Y : M) :
    ∃ C, ∀ i u v, s.mem i G → s.mem u Y → s.mem v Y → s.mem (s.pair i (s.pair u v)) C := by
  have pairBound (a b : M) :
      ∃ C, ∀ x y, s.mem x a → s.mem y b → s.mem (s.pair x y) C := by
    obtain ⟨d,hd⟩ := h.binUnion a b
    obtain ⟨p,hp⟩ := h.power d
    obtain ⟨q,hq⟩ := h.power p
    refine ⟨q,fun x y hx hy => (hq _).mpr ?_⟩
    have hx' := (hd x).mpr (.inl hx)
    have hy' := (hd y).mpr (.inr hy)
    intro z hz
    apply (hp _).mpr
    intro t ht
    rcases (h.kap x y z).mp hz with hu|hu
    · rcases (hu _).mp ht with rfl|rfl <;> exact hx'
    · rcases (hu _).mp ht with rfl|rfl
      · exact hx'
      · exact hy'
  obtain ⟨d,hd⟩ := pairBound Y Y
  obtain ⟨c,hc⟩ := pairBound G d
  exact ⟨c,fun i u v hi hu hv => hc _ _ hi (hd _ _ hu hv)⟩

theorem successor (h : Models s) (G S X A : M) : ∃ Y B, Next s G S X A Y B := by
  obtain ⟨P,hP⟩ := h.power X
  obtain ⟨Y,hY⟩ : ∃ Y, ∀ U, s.mem U Y ↔ s.mem U P ∧ Supported s G S X A U := by
    separate_fo h
  have hy : Powers s G S X A Y :=
    fun U => (hY U).trans ⟨And.right,fun hU => ⟨(hP U).mpr hU.1,hU⟩⟩
  obtain ⟨C,hC⟩ := bound h G Y
  obtain ⟨B,hB⟩ : ∃ B, ∀ t, s.mem t B ↔ s.mem t C ∧ ∃ g U V, t = s.pair g (s.pair U V) ∧
      s.mem g G ∧ s.mem U Y ∧ s.mem V Y ∧ Carries s X A g U V := by separate_fo h
  refine ⟨Y,B,hy,fun t => (hB t).trans ⟨And.right,fun hp => ⟨?_,hp⟩⟩⟩
  obtain ⟨g,U,V,rfl,hg,hu,hv,_⟩ := hp
  exact hC g U V hg hu hv

theorem next_unique (h : Models s) {Y' B' : M}
    (a : Next s G S X A Y B) (b : Next s G S X A Y' B') : Y = Y' ∧ B = B' := by
  have hy := h.ext fun U => (a.1 U).trans (b.1 U).symm
  subst Y'
  exact ⟨rfl,h.ext fun t => (a.2 t).trans (b.2 t).symm⟩

theorem transfer (h : Models s) (b : Lift s G X A Y B)
    (hg : s.mem g G) (hu : s.mem U Y) (hv : s.mem V Y) :
    act s B g U V ↔ Carries s X A g U V := by
  refine (b _).trans ⟨?_,fun c => ⟨g,U,V,rfl,hg,hu,hv,c⟩⟩
  rintro ⟨k,P,Q,e,_,_,_,c⟩
  obtain ⟨rfl,e'⟩ := h.pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
  exact c

/-- The relation Carries agrees with the literal direct image. -/
theorem direct (pg : Perm s X A g) (hu : Sub s U X) (hv : Sub s V X) :
    Carries s X A g U V ↔
      ∀ y, s.mem y V ↔ s.mem y X ∧ ∃ x, s.mem x U ∧ act s A g x y := by
  constructor
  · intro c y
    constructor
    · intro hy
      obtain ⟨x,hx,a⟩ := pg.2.1 y (hv _ hy)
      exact ⟨hv _ hy,x,(c _ _ hx (hv _ hy) a).mpr hy,a⟩
    · rintro ⟨hy,x,hx,a⟩
      exact (c _ _ (hu _ hx) hy a).mp hx
  · intro p x y hx hy a
    constructor
    · exact fun xu => (p y).mpr ⟨hy,x,xu,a⟩
    · intro yv
      obtain ⟨_,w,wu,aw⟩ := (p y).mp yv
      have e := pg.2.2.2 _ _ _ hx (hu _ wu) hy a aw
      exact e.symm ▸ wu

end ZF.Tower
