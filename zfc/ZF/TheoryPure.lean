import ZF.TheoryErase

/-!
# Ordinary ZFC and the conservativity theorem

`PureZFC` uses plain equality and membership, Separation and the usual
total functional Replacement scheme. All of its formulas are proved pure.
The theorem `pure_iff` transfers *syntactic* provability in both directions.
Its proof uses the checked completeness and soundness of the finite calculus.
-/

namespace ZF
open Erase Function SetAx Henkin

namespace SetAx
variable {M : Type} {s : Str M} {v : Nat → M}

/-- For every x in A there exists a y such that for every z, q(x,z)
iff z = y. Under this hypothesis the set of all outputs exists. -/
def total (q : Form) : Form :=
  allV 0 ((allV 3 ((m 3 0).imp (.ex 2 (allV 4 (bic (shift 3 q) (e 4 2)))))).imp
    (.ex 1 (allV 4 (bic (m 4 1) (.ex 3 (both (m 3 0) (shift 3 q)))))))

def func (q : Form) : Form :=
  let k := formBound q + 2
  .ex k (allV 1 (bic q (e 1 k)))

theorem evTotal (q : Form) : (total q).eval s v ↔
    ∀ A, (∀ x, s.mem x A → ∃ y, ∀ z,
      q.eval s (update (update (dropV 3 v) 0 x) 1 z) ↔ z = y) →
      ∃ B, ∀ y, s.mem y B ↔ ∃ x, s.mem x A ∧
        q.eval s (update (update (dropV 3 v) 0 x) 1 y) := by
  have h1 : ∀ a x y z,
      dropV 3 (update (update (update (update v 0 a) 3 x) 2 y) 4 z) =
      update (update (dropV 3 v) 0 x) 1 z := by
    intro a x y z
    rw [drop_update 3 1 z,drop_fresh (show 2 < 3 by decide),
      drop_update 3 0 x,drop_fresh (show 0 < 3 by decide)]
  have h2 : ∀ a b y x,
      dropV 3 (update (update (update (update v 0 a) 1 b) 4 y) 3 x) =
      update (update (dropV 3 v) 0 x) 1 y := by
    intro a b y x
    rw [drop_update 3 0 x,drop_update 3 1 y,
      drop_fresh (show 1 < 3 by decide),drop_fresh (show 0 < 3 by decide)]
    funext i
    cases i with
    | zero => simp
    | succ i => cases i <;> simp
  simp [total,evAll,evBic,evBoth,Form.eval,evShift,m,e,Term.eval,h1,h2]

theorem evFunc (q : Form) : (func q).eval s v ↔
    ∃ y, ∀ z, q.eval s (update v 1 z) ↔ z = y := by
  let k := formBound q + 2
  have hn : k ≠ 1 := by unfold k; omega
  change (Form.ex k (allV 1 (bic q (e 1 k)))).eval s v ↔ _
  simp only [Form.eval,evAll,evBic,e,Term.eval,update_self,update_of_ne hn]
  refine exists_congr fun y => forall_congr' fun z => ?_
  apply iff_congr _ Iff.rfl
  apply form_agree
  intro i hi
  by_cases h : i = 1
  · subst i; simp
  · rw [update_of_ne h,update_of_ne h,update_of_ne (show i ≠ k by unfold k; omega)]

theorem pure_shiftT (n : Nat) {a : Term} (ha : Bare a) : Bare (shiftT n a) := by
  cases a <;> trivial

theorem pure_shift (n : Nat) {p : Form} (hp : PureForm p) : PureForm (shift n p) := by
  induction p with
  | bot => trivial
  | eq | mem => exact ⟨pure_shiftT _ hp.1,pure_shiftT _ hp.2⟩
  | imp _ _ ih jh => exact ⟨ih hp.1,jh hp.2⟩
  | ex _ _ ih => exact ih hp

theorem pure_func {p : Form} (hp : PureForm p) : PureForm (func p) := by
  simp [func,allV,bic,e,neg,both,PureForm,Bare,hp]

theorem pure_base {p : Form} (hp : Base p) : PureForm p := by
  cases hp <;> simp [extensionality,emptySet,pairing,unionAx,power,infinityAx,foundation,
    choice,kpF,upairF,allV,bic,e,m,both,neg,either,PureForm,Bare]

end SetAx

/-- Pure first-order ZFC. There are no set constants or operation symbols
in the object formulas of this theory. -/
inductive PureZFC : Form → Prop where
  | base {p} : Base p → PureZFC p
  | sep (q) : PureForm q → PureZFC (SetAx.sep q)
  | total (q) : PureForm q → PureZFC (SetAx.total q)

theorem PureZFC.pure {p} (h : PureZFC p) : PureForm p := by
  cases h with
  | base h => exact pure_base h
  | sep q h => simp [SetAx.sep,allV,bic,m,both,neg,PureForm,Bare,pure_shift 2 h]
  | total q h => simp [SetAx.total,allV,bic,e,m,both,neg,PureForm,Bare,pure_shift 3 h]

variable {M : Type} {s t : Str M}

def PureModels (s : Str M) : Prop := ∀ q, PureZFC q → ∀ v, q.eval s v

theorem Models.reduct (h : Models s) : PureModels s := by
  intro q hq v
  cases hq with
  | base hb => exact h _ (.base hb) _
  | sep q _ => exact h _ (.sep q) _
  | total q _ =>
    apply (evTotal _).mpr
    intro A hu
    apply h.repl
    intro x hx
    obtain ⟨y,hy⟩ := hu x hx
    exact ⟨y,(hy y).mpr rfl,fun z hz => (hy z).mp hz⟩

theorem PureModels.transfer (h : PureModels s) (hm : s.mem = t.mem) : PureModels t :=
  fun p hp v => (pure_eval hm hp.pure).mp (h p hp v)

theorem PureModels.psep (h : PureModels s) (A : M) (q : Form) (hq : PureForm q)
    (v : Nat → M) : ∃ B, ∀ x, s.mem x B ↔ s.mem x A ∧ q.eval s (update v 0 x) := by
  have t := (evSep q).mp (h _ (.sep q hq) (padV v 2))
  rw [drop_pad] at t
  exact t A

/-- Separate the set of inputs with a unique output before applying
total Replacement. This justifies the partial version of the scheme. -/
theorem PureModels.prepl (h : PureModels s) (A : M) (q : Form) (hq : PureForm q)
    (v : Nat → M) : ∃ B, ∀ y, s.mem y B ↔ ∃ x, s.mem x A ∧
      ∀ z, q.eval s (update (update v 0 x) 1 z) ↔ z = y := by
  obtain ⟨D,hD⟩ := h.psep A (func q) (pure_func hq) v
  have t := (evTotal q).mp (h _ (.total q hq) (padV v 3))
  rw [drop_pad] at t
  obtain ⟨B,hB⟩ := t D (fun x hx => (evFunc _).mp ((hD x).mp hx).2)
  refine ⟨B,fun y => (hB y).trans (exists_congr fun x => ?_)⟩
  rw [hD,evFunc]
  constructor
  · rintro ⟨⟨hx,⟨a,ha⟩⟩,hy⟩
    have he := (ha y).mp hy
    exact ⟨hx,he.symm ▸ ha⟩
  · rintro ⟨hx,hy⟩
    exact ⟨⟨hx,⟨y,hy⟩⟩,(hy y).mpr rfl⟩

theorem PureModels.withDefs (h : PureModels s) (hd : Defined s) : Models s := by
  intro q hq v
  cases hq with
  | base hb => exact h _ (.base hb) _
  | zeroDef =>
    have he := (hd.zero s.zero).mp rfl
    simpa [zeroDef,evAll,evNeg,Form.eval,Term.eval] using he
  | pairDef =>
    simp [pairDef,kpF,upairF,evAll,evBic,evEither,e,m,Form.eval,Term.eval]
    intro p a b
    simpa [Kuratowski,Unordered] using hd.pair p a b
  | sep q =>
    apply (evSep _).mpr
    intro A
    obtain ⟨B,hB⟩ := h.psep A (purify q) (purify_pure q) (dropV 2 v)
    exact ⟨B,fun x => (hB x).trans (and_congr Iff.rfl (eval_purify hd _ _))⟩
  | repl q =>
    apply (evRepl _).mpr
    intro A
    obtain ⟨B,hB⟩ := h.prepl A (purify q) (purify_pure q) (dropV 3 v)
    exact ⟨B,fun y => (hB y).trans (exists_congr fun _ =>
      and_congr Iff.rfl (forall_congr' fun _ => iff_congr (eval_purify hd _ _) Iff.rfl))⟩

/-- Expand any pure model on its existing domain and membership relation.
The two original uninterpreted fields, unused by every pure formula, are
replaced by the objects supplied by Empty Set and Pairing. -/
theorem PureModels.expand (h : PureModels s) : ∃ t : Str M, s.mem = t.mem ∧ Models t := by
  have hExt := h _ (.base .ext) (fun _ => s.zero)
  simp [extensionality,evAll,evBic,e,m,Form.eval,Term.eval] at hExt
  have he := h _ (.base .empty) (fun _ => s.zero)
  simp [emptySet,evAll,evNeg,m,Form.eval,Term.eval] at he
  obtain ⟨z,hz⟩ := he
  have hp := h _ (.base .pair) (fun _ => s.zero)
  simp [pairing,upairF,evAll,evBic,evEither,e,m,Form.eval,Term.eval] at hp
  let u : M → M → M := fun a b => Classical.choose (hp a b)
  have hu : ∀ a b, Unordered s (u a b) a b := fun a b => Classical.choose_spec (hp a b)
  have ui : ∀ a b x, x = u a b ↔ Unordered s x a b := by
    intro a b x
    refine ⟨fun he => he.symm ▸ hu a b,fun hx => ?_⟩
    exact hExt x (u a b) (fun t => (hx t).trans (hu a b t).symm)
  let k := fun a b => u (u a a) (u a b)
  let t : Str M := ⟨s.mem,z,k⟩
  have hd : Defined t := by
    constructor
    · change ∀ x, x = z ↔ ∀ y, ¬ s.mem y x
      intro x
      refine ⟨fun e => e.symm ▸ hz,fun hx => ?_⟩
      exact hExt x z (fun y => ⟨fun h1 => (hx y h1).elim,fun h1 => (hz y h1).elim⟩)
    · change ∀ x a b, x = k a b ↔ Kuratowski s x a b
      intro x a b
      unfold k
      rw [ui]
      exact forall_congr' fun y => iff_congr Iff.rfl (or_congr (ui a a y) (ui a b y))
  exact ⟨t,rfl,(h.transfer (t:=t) rfl).withDefs hd⟩

/-- Every formal proof in the expanded presentation yields a formal proof
of the translated statement from ordinary first-order ZFC, and conversely. -/
theorem pure_iff (p : Form) : Proves PureZFC (purify p) ↔ Proves ZFC p := by
  constructor
  · intro hp
    apply complete
    intro M _ s hs v
    have hm : Models s := hs
    exact (eval_purify hm.defined v p).mp (sound hp M s hm.reduct v)
  · intro hp
    apply complete
    intro M _ s hs v
    have hm : PureModels s := hs
    obtain ⟨t,he,ht⟩ := hm.expand
    exact (pure_eval he (purify_pure p)).mpr ((eval_purify ht.defined v p).mpr (sound hp M t ht v))

end ZF
