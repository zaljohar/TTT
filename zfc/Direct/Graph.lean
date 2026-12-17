import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Basic

/-!
A layered universal graph. The n-th layer here refers to *time* in an
auxiliary construction, unrelated to the levels of the coloured rays.
No two vertices introduced at one time are adjacent, so back-and-forth
can cover one whole time slice at each step in each direction.
-/

namespace Direct.Layer

universe u
variable (C : Type u)

/-- A register able to address all the vertices from earlier times. -/
def Tape : ℕ → Type u
  | 0 => ULift ℕ
  | n+1 => Tape n ⊕ (C × Tape n × (Tape n → Prop))

structure Vertex where
  time : ℕ
  colour : C
  tag : Tape C time
  test : Tape C time → Prop

variable {C}

private theorem addresses (C : Type u) (n : ℕ) :
    ∃ f : {v : Vertex C // v.time < n} → Tape C n, Function.Injective f := by
  induction n with
  | zero =>
    exact ⟨fun x => False.elim (Nat.not_lt_zero _ x.property),
      fun x => False.elim (Nat.not_lt_zero _ x.property)⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    let last : {v : Vertex C // v.time = n} → C × Tape C n × (Tape C n → Prop) :=
      fun x => ⟨x.val.colour, x.property ▸ x.val.tag, x.property ▸ x.val.test⟩
    have hl : Function.Injective last := by
      rintro ⟨⟨k,c,b,g⟩, hk⟩ ⟨⟨j,d,a,h⟩, hj⟩
      change k = n at hk
      change j = n at hj
      subst k
      subst j
      simp [last]
    let step : {v : Vertex C // v.time < n+1} → Tape C n ⊕ (C × Tape C n × (Tape C n → Prop)) :=
      fun x => if p : x.val.time < n then Sum.inl (f ⟨x.val,p⟩)
        else Sum.inr (last ⟨x.val, Nat.eq_of_lt_succ_of_not_lt x.property p⟩)
    refine ⟨step, ?_⟩
    intro x y q
    change step x = step y at q
    dsimp only [step] at q
    split at q <;> split at q
    · have e := congrArg Subtype.val (hf (Sum.inl.inj q))
      exact Subtype.ext e
    · contradiction
    · contradiction
    · have e := congrArg Subtype.val (hl (Sum.inr.inj q))
      exact Subtype.ext e

noncomputable def addr (n : ℕ) : {v : Vertex C // v.time < n} → Tape C n :=
  Classical.choose (addresses C n)

theorem addr_inj (n : ℕ) : Function.Injective (addr (C := C) n) :=
  Classical.choose_spec (addresses C n)

variable (R : C → C → Prop)

def edge (x y : Vertex C) : Prop :=
  R x.colour y.colour ∧
  ((∃ h : y.time < x.time, x.test (addr x.time ⟨y,h⟩)) ∨
   (∃ h : x.time < y.time, y.test (addr y.time ⟨x,h⟩)))

theorem edge_perm (x y : Vertex C) (h : edge R x y) : R x.colour y.colour := h.1

theorem edge_symm (sym : Symmetric R) : Symmetric (edge R) :=
  fun _ _ h => ⟨sym h.1, h.2.symm⟩

theorem no_same {x y : Vertex C} (p : x.time = y.time) : ¬ edge R x y := by
  rintro ⟨_, ⟨h,_⟩ | ⟨h,_⟩⟩ <;> omega

theorem edge_irrefl (x : Vertex C) : ¬ edge R x x := no_same R rfl

def fresh (n : ℕ) (c : C) (b : Tape C n) (P : Vertex C → Prop) : Vertex C :=
  ⟨n,c,b,fun t => ∃ y : {v : Vertex C // v.time < n}, addr n y = t ∧ P y.val⟩

theorem fresh_tag {n : ℕ} {c d : C} {b a : Tape C n} {P Q : Vertex C → Prop}
    (h : fresh n c b P = fresh n d a Q) : b = a := by
  simp only [fresh, Vertex.mk.injEq, heq_eq_eq] at h
  exact h.2.2.1

theorem fresh_spec {n : ℕ} (c : C) (b : Tape C n) (P : Vertex C → Prop)
    (y : Vertex C) (hy : y.time < n) : edge R (fresh n c b P) y ↔ R c y.colour ∧ P y := by
  change R c y.colour ∧ ((∃ h : y.time < n, ∃ z : {v : Vertex C // v.time < n},
    addr n z = addr n ⟨y,h⟩ ∧ P z.val) ∨ (∃ h : n < y.time, _)) ↔ _
  constructor
  · rintro ⟨hr,⟨h,z,e,p⟩|⟨h,_⟩⟩
    · rw [addr_inj n e] at p
      exact ⟨hr,p⟩
    · omega
  · rintro ⟨hr,p⟩
    exact ⟨hr,Or.inl ⟨hy,⟨y,hy⟩,rfl,p⟩⟩

private def Bounded (P : Vertex C → Vertex C → Prop) :=
  ∃ n : ℕ, ∀ x y, P x y → x.time < n ∧ y.time < n

variable (S : C → C → Prop)

/-- A relation describing a partial isomorphism, with S relating colours. -/
structure MatchAt (P : Vertex C → Vertex C → Prop) : Prop where
  color : ∀ {x y}, P x y → S x.colour y.colour
  equiv : ∀ {x y z w}, P x y → P z w → (x = z ↔ y = w)
  graph : ∀ {x y z w}, P x y → P z w → (edge R x z ↔ edge R y w)

private def compatible :=
  ∀ ⦃a b c d⦄, S a b → S c d → (R a c ↔ R b d)

private def flipRel {A : Type u} (P : A → A → Prop) := fun x y => P y x

private theorem extendLeft (sym : Symmetric R) (comp : compatible R S)
    (P : Vertex C → Vertex C → Prop) (iso : MatchAt R S P) (bnd : Bounded P) (k : ℕ) :
    ∃ Q : Vertex C → Vertex C → Prop, MatchAt R S Q ∧ Bounded Q ∧
      (∀ x y, P x y → Q x y) ∧
      ∀ x, x.time = k → (∃ c, S x.colour c) → ∃ y, Q x y := by
  classical
  obtain ⟨m,b⟩ := bnd
  let n := m+k+1
  have bo : ∀ x y, P x y → x.time < n ∧ y.time < n := by
    intro x y p
    have q := b x y p
    dsimp [n]
    omega
  let W := {x : Vertex C // x.time = k ∧ (∃ c, S x.colour c) ∧ ¬∃ y, P x y}
  let val : W → {x : Vertex C // x.time < n} :=
    fun x => ⟨x.val, by rw [x.property.1]; dsimp [n]; omega⟩
  let col : W → C := fun x => Classical.choose x.property.2.1
  let goal : W → Vertex C → Prop := fun x y => ∃ z, P z y ∧ edge R x.val z
  let dst : W → Vertex C := fun x => fresh n (col x) (addr n (val x)) (goal x)
  have dt (x : W) : (dst x).time = n := rfl
  have dc (x : W) : S x.val.colour (dst x).colour := Classical.choose_spec x.property.2.1
  have inj : Function.Injective dst := by
    intro x z hz
    have ev := congrArg Subtype.val (addr_inj n (fresh_tag hz))
    exact Subtype.ext ev
  have off (x : W) (z w : Vertex C) (p : P z w) : x.val ≠ z ↔ dst x ≠ w := by
    have hx : x.val ≠ z := by
      rintro rfl
      exact x.property.2.2 ⟨w,p⟩
    have hw : dst x ≠ w := fun h => by
      have hh := bo z w p
      rw [← h,dt] at hh
      omega
    exact iff_of_true hx hw
  have cross (x : W) (z w : Vertex C) (p : P z w) : edge R x.val z ↔ edge R (dst x) w := by
    rw [show dst x = fresh n (col x) (addr n (val x)) (goal x) from rfl,
        fresh_spec R _ _ _ _ (bo z w p).2]
    constructor
    · intro h
      exact ⟨(comp (dc x) (iso.color p)).mp h.1, z,p,h⟩
    · rintro ⟨_,v,hv,h⟩
      rw [← (iso.equiv hv p).mpr rfl]
      exact h
  let Q := fun z w => P z w ∨ ∃ x : W, z = x.val ∧ w = dst x
  refine ⟨Q,⟨?_,?_,?_⟩,?_,fun _ _ p => Or.inl p,?_⟩
  · rintro x y (h|⟨v,rfl,rfl⟩)
    · exact iso.color h
    · exact dc v
  · rintro x y z w (h|⟨v,rfl,rfl⟩) (g|⟨u,rfl,rfl⟩)
    · exact iso.equiv h g
    · rw [eq_comm, @eq_comm _ y]
      exact not_iff_not.mp (off u x y h)
    · exact not_iff_not.mp (off v z w g)
    · exact ⟨fun q => congrArg dst (Subtype.ext q), fun q => congrArg Subtype.val (inj q)⟩
  · rintro x y z w (h|⟨v,rfl,rfl⟩) (g|⟨u,rfl,rfl⟩)
    · exact iso.graph h g
    · exact ⟨fun a => edge_symm R sym ((cross u x y h).mp (edge_symm R sym a)),
        fun a => edge_symm R sym ((cross u x y h).mpr (edge_symm R sym a))⟩
    · exact cross v z w g
    · exact iff_of_false (no_same R (v.property.1.trans u.property.1.symm))
        (no_same R ((dt v).trans (dt u).symm))
  · refine ⟨n+1,?_⟩
    rintro x y (h|⟨v,rfl,rfl⟩)
    · have q := bo x y h
      omega
    · rw [dt,v.property.1]
      dsimp [n]
      omega
  · intro x hx hs
    by_cases p : ∃ y, P x y
    · obtain ⟨y,h⟩ := p
      exact ⟨y,Or.inl h⟩
    · let v : W := ⟨x,hx,hs,p⟩
      exact ⟨dst v,Or.inr ⟨v,rfl,rfl⟩⟩

private theorem bounded_flip {P : Vertex C → Vertex C → Prop} (b : Bounded P) :
    Bounded (flipRel P) := by
  obtain ⟨n,h⟩ := b
  exact ⟨n, fun x y p => (h y x p).symm⟩

private theorem iso_flip {P : Vertex C → Vertex C → Prop} (iso : MatchAt R S P) :
    MatchAt R (flipRel S) (flipRel P) :=
  ⟨fun h => iso.color h, fun p q => (iso.equiv p q).symm, fun p q => (iso.graph p q).symm⟩

private structure Stage where
  rel : Vertex C → Vertex C → Prop
  iso : MatchAt R S rel
  bnd : Bounded rel

private theorem extendBoth (sym : Symmetric R) (comp : compatible R S)
    (k : ℕ) (p : Stage R S) :
    ∃ q : Stage R S, (∀ x y, p.rel x y → q.rel x y) ∧
      (∀ x, x.time = k → (∃ c, S x.colour c) → ∃ y, q.rel x y) ∧
      (∀ y, y.time = k → (∃ c, S c y.colour) → ∃ x, q.rel x y) := by
  obtain ⟨P,Pi,Pb,inc,le⟩ := extendLeft R S sym comp p.rel p.iso p.bnd k
  have cmp : compatible R (flipRel S) := fun _ _ _ _ h g => (comp h g).symm
  obtain ⟨T,Ti,Tb,ince,re⟩ := extendLeft R (flipRel S) sym cmp (flipRel P)
    (iso_flip R S Pi) (bounded_flip Pb) k
  refine ⟨⟨flipRel T,iso_flip R (flipRel S) Ti,bounded_flip Tb⟩,
    fun x y h => ince y x (inc x y h),?_,re⟩
  intro x h hs
  obtain ⟨y,hy⟩ := le x h hs
  exact ⟨y,ince y x hy⟩

/-- Any stage-bounded match extends simultaneously over all eligible colours on both sides. -/
theorem backAndForth (sym : Symmetric R)
    (comp : ∀ ⦃a b c d⦄, S a b → S c d → (R a c ↔ R b d))
    (P : Vertex C → Vertex C → Prop) (iso : MatchAt R S P)
    (bnd : ∃ n : ℕ, ∀ x y, P x y → x.time < n ∧ y.time < n) :
    ∃ Q : Vertex C → Vertex C → Prop, MatchAt R S Q ∧
      (∀ x y, P x y → Q x y) ∧
      (∀ x, (∃ c, S x.colour c) → ∃ y, Q x y) ∧
      (∀ y, (∃ c, S c y.colour) → ∃ x, Q x y) := by
  classical
  let step (n : ℕ) (p : Stage R S) := Classical.choose (extendBoth R S sym comp n p)
  let chain : ℕ → Stage R S := Nat.rec ⟨P,iso,bnd⟩ step
  have inc (i j : ℕ) (h : i ≤ j) (x y : Vertex C) (p : (chain i).rel x y) :
      (chain j).rel x y := by
    induction h with
    | refl => exact p
    | @step k _ ih =>
      exact (Classical.choose_spec (extendBoth R S sym comp k (chain k))).1 x y ih
  let Q := fun x y => ∃ n, (chain n).rel x y
  refine ⟨Q,⟨?_,?_,?_⟩,fun _ _ h => ⟨0,h⟩,?_,?_⟩
  · rintro x y ⟨n,h⟩
    exact (chain n).iso.color h
  · rintro x y z w ⟨i,h⟩ ⟨j,g⟩
    exact (chain (max i j)).iso.equiv (inc i _ (le_max_left ..) x y h)
      (inc j _ (le_max_right ..) z w g)
  · rintro x y z w ⟨i,h⟩ ⟨j,g⟩
    exact (chain (max i j)).iso.graph (inc i _ (le_max_left ..) x y h)
      (inc j _ (le_max_right ..) z w g)
  · intro x h
    obtain ⟨y,hy⟩ := (Classical.choose_spec (extendBoth R S sym comp x.time
      (chain x.time))).2.1 x rfl h
    exact ⟨y,x.time+1,hy⟩
  · intro y h
    obtain ⟨x,hx⟩ := (Classical.choose_spec (extendBoth R S sym comp y.time
      (chain y.time))).2.2 y rfl h
    exact ⟨x,y.time+1,hx⟩

theorem timeBound (A : Set (Vertex C)) (fin : A.Finite) : ∃ n, ∀ x ∈ A, x.time < n := by
  induction A, fin using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a A _ _ ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n + a.time + 1,?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|p
    · omega
    · have q := h x p
      omega

/-- Homogeneity on all finite sets for the full coloured language. -/
theorem homogeneous (sym : Symmetric R) (f : Vertex C → Vertex C)
    (A : Set (Vertex C)) (fin : A.Finite) (inj : Set.InjOn f A)
    (col : ∀ x ∈ A, (f x).colour = x.colour)
    (graph : ∀ x ∈ A, ∀ y ∈ A, edge R (f x) (f y) ↔ edge R x y) :
    ∃ e : Equiv.Perm (Vertex C), (∀ x ∈ A, e x = f x) ∧
      (∀ x, (e x).colour = x.colour) ∧ ∀ x y, edge R (e x) (e y) ↔ edge R x y := by
  let P := fun x y => x ∈ A ∧ f x = y
  have iso : MatchAt R Eq P := by
    constructor
    · rintro x y ⟨h,rfl⟩
      exact (col x h).symm
    · rintro x y z w ⟨h,rfl⟩ ⟨g,rfl⟩
      exact ⟨congrArg f,inj h g⟩
    · rintro x y z w ⟨h,rfl⟩ ⟨g,rfl⟩
      exact (graph x h z g).symm
  obtain ⟨n,h⟩ := timeBound A fin
  obtain ⟨m,g⟩ := timeBound (f '' A) (fin.image f)
  have bd : Bounded P := by
    refine ⟨n+m,?_⟩
    rintro x y ⟨p,rfl⟩
    have a := h x p
    have b := g (f x) ⟨x,p,rfl⟩
    omega
  obtain ⟨Q,M,inc,dom,ran⟩ := backAndForth R Eq sym (by intros; subst_vars; rfl) P iso bd
  have d (x) := dom x ⟨_,rfl⟩
  let e := fun x => Classical.choose (d x)
  have em (x) : Q x (e x) := Classical.choose_spec (d x)
  have bij : Function.Bijective e := by
    constructor
    · exact fun {x y} => (M.equiv (em x) (em y)).mpr
    · intro y
      obtain ⟨x,hx⟩ := ran y ⟨_,rfl⟩
      exact ⟨x,(M.equiv (em x) hx).mp rfl⟩
  exact ⟨Equiv.ofBijective e bij,fun x hx => (M.equiv (em x) (inc x (f x) ⟨hx,rfl⟩)).mp rfl,
    fun x => (M.color (em x)).symm,fun x y => (M.graph (em x) (em y)).symm⟩

theorem tags (C : Type u) (n : ℕ) : ∃ f : ℕ → Tape C n, Function.Injective f := by
  induction n with
  | zero => exact ⟨fun i => ULift.up i,fun _ _ h => congrArg ULift.down h⟩
  | succ n ih =>
    obtain ⟨f,h⟩ := ih
    exact ⟨fun i => Sum.inl (f i),fun _ _ p => h (Sum.inl.inj p)⟩


theorem freshFamily {ι : Type*} [Finite ι] (A : Set (Vertex C)) (fin : A.Finite)
    (c : ι → C) (p : ι → Vertex C → Prop) :
    ∃ f : ι → Vertex C, Function.Injective f ∧ (∀ i, f i ∉ A) ∧
      (∀ i, (f i).colour = c i) ∧ (∀ i j, ¬ edge R (f i) (f j)) ∧
      ∀ i, ∀ y ∈ A, edge R (f i) y ↔ R (c i) y.colour ∧ p i y := by
  obtain ⟨n,h⟩ := timeBound A fin
  obtain ⟨b,hb⟩ := tags C n
  obtain ⟨m,⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let f := fun i => fresh n (c i) (b (e i).val) (p i)
  refine ⟨f, fun i j q => e.injective (Fin.ext (hb (fresh_tag q))), ?_,fun _ => rfl,
    fun _ _ => no_same R rfl, fun i y hy => fresh_spec R _ _ _ y (h y hy)⟩
  exact fun i hi => Nat.lt_irrefl n (h (f i) hi)

theorem freshPoint (A : Set (Vertex C)) (fin : A.Finite) (c : C) (p : Vertex C → Prop) :
    ∃ x : Vertex C, x ∉ A ∧ x.colour = c ∧
      ∀ y ∈ A, edge R x y ↔ R c y.colour ∧ p y := by
  obtain ⟨n,h⟩ := timeBound A fin
  obtain ⟨b,_⟩ := tags C n
  exact ⟨fresh n c (b 0) p, fun hi => Nat.lt_irrefl n (h _ hi), rfl,
    fun y hy => fresh_spec R _ _ _ y (h y hy)⟩

/-- Every individual colour contains a copy of the whole vertex type. -/
theorem colourCopy (c : C) : ∃ f : Vertex C → Vertex C,
    Function.Injective f ∧ (∀ x, (f x).colour = c) := by
  let f := fun x : Vertex C => fresh (x.time+1) c
    (addr (x.time+1) ⟨x,Nat.lt_succ_self _⟩) (fun _ => False)
  refine ⟨f,?_,fun _ => rfl⟩
  rintro ⟨n,a,b,p⟩ ⟨m,d,e,q⟩ h
  have k : n+1 = m+1 := congrArg Vertex.time h
  have h' := Nat.succ.inj k
  subst m
  have eq := congrArg Subtype.val (addr_inj (n+1) (fresh_tag h))
  exact eq

/-- Comparison of the full graph with a tail after forgetting selected colours. -/
theorem move (sym : Symmetric R)
    (comp : ∀ ⦃a b c d⦄, S a b → S c d → (R a c ↔ R b d))
    (total : ∀ a, ∃ b, S a b) :
    ∃ σ : Vertex C → Vertex C, Function.Injective σ ∧
      (∀ x, S x.colour (σ x).colour) ∧
      (∀ x y, edge R (σ x) (σ y) ↔ edge R x y) ∧
      (∀ y, (∃ c, S c y.colour) → ∃ x, σ x = y) := by
  obtain ⟨Q,M,_,dom,ran⟩ := backAndForth R S sym comp (fun _ _ => False)
    ⟨fun h => h.elim,fun h => h.elim,fun h => h.elim⟩ ⟨0,fun _ _ h => h.elim⟩
  let f := fun x => Classical.choose (dom x (total _))
  have p (x) : Q x (f x) := Classical.choose_spec (dom x (total _))
  refine ⟨f,fun x y h => (M.equiv (p x) (p y)).mpr h,fun x => M.color (p x),
    fun x y => (M.graph (p x) (p y)).symm,?_⟩
  intro y h
  obtain ⟨x,hx⟩ := ran y h
  exact ⟨x,(M.equiv (p x) hx).mp rfl⟩

end Direct.Layer
