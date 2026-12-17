import ZF.LeastStandard
import ZF.TheoryPure

/-!
A family of actual derivability statements in pure first-order ZFC.
The depth n indexes a family of different finite formulas. The universal
quantifier over n in each_bound belongs to Lean's metatheory.
-/
namespace ZF.Code.Finite
open Direct.DB SetAx
variable {M : Type}

def Depth (s : Str M) : Nat → M → Prop
  | 0, u => u = o s
  | n+1, u => u = o s ∨ ∃ x y, u = c s x y ∧ Depth s n x ∧ Depth s n y

theorem depth_mono {s : Str M} {n k : Nat} {u : M} (h : Depth s n u) (hk : n ≤ k) :
    Depth s k u := by
  induction n generalizing k u with
  | zero =>
    cases k with
    | zero => exact h
    | succ => exact Or.inl h
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rcases h with he|⟨a,b,e,ha,hb⟩
      · exact Or.inl he
      · exact Or.inr ⟨a,b,e,ih ha (Nat.le_of_succ_le_succ hk),ih hb (Nat.le_of_succ_le_succ hk)⟩

theorem generated_iff_depth {s : Str M} {u : M} :
    Generated s u ↔ ∃ n, Depth s n u := by
  constructor
  · intro hu
    induction hu with
    | zero => exact ⟨0,rfl⟩
    | @pair a b _ _ ih jh =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨k,hk⟩ := jh
      exact ⟨max n k + 1,Or.inr ⟨a,b,rfl,depth_mono hn (Nat.le_max_left _ _),
        depth_mono hk (Nat.le_max_right _ _)⟩⟩
  · rintro ⟨n,h⟩
    induction n generalizing u with
    | zero =>
      change u = o s at h
      subst u
      exact .zero
    | succ _ ih =>
      rcases h with rfl|⟨a,b,rfl,ha,hb⟩
      · exact .zero
      · exact .pair (ih ha) (ih hb)

/-- Slot zero is the only free slot. At a pair, reuse that slot as a
    bound variable running over its two immediate constituents. Thus one
    copy of the old formula suffices in a successor formula. -/
def depthForm : Nat → Form
  | 0 => .eq (.var 0) .zero
  | n+1 => either (.eq (.var 0) .zero)
      (.ex 1 (.ex 2 (both (.eq (.var 0) (.pair (.var 1) (.var 2)))
        (allV 0 ((either (e 0 1) (e 0 2)).imp (depthForm n))))))

theorem depth_correct (n : Nat) (s : Str M) (v : Nat → M) :
    (depthForm n).eval s v ↔ Depth s n (v 0) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [depthForm,evEither,Form.eval,evBoth,evAll,Term.eval,e,ih,Depth]
    simp [o,c]

theorem depth_scoped (n : Nat) (A : Nat → Prop) (ha : A 0) :
    (depthForm n).scoped A := by
  induction n generalizing A with
  | zero => exact ⟨ha,trivial⟩
  | succ n ih =>
    simp only [depthForm,either,both,neg,allV,e,Form.scoped,Term.scoped]
    have r := ih (fun i => i = 0 ∨ i = 2 ∨ i = 1 ∨ A i) (.inl rfl)
    simp [r,ha]

def Refutes (s : Str M) (u : M) : Prop :=
  ∃ H, Domain s H ∧ s.mem u H ∧ ∀ b, Guard s u b → s.mem (bad s) b

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def refutesQ : Predicate Refutes := by reify_fo

private theorem scoped_pred (P : {N : Type} → Str N → N → Prop)
    (t : Quote.Tree) (h : t.ok 1 = true)
    (e : ∀ {N : Type} (r : Str N) (v : Nat → N), t.eval r v ↔ P r (v 0)) :
    (Quote.predicate P t h e).form.scoped (fun i => i = 0 ∨ False) :=
  Quote.Tree.compile_scoped h (fun _ hi => Or.inl (Nat.lt_one_iff.mp hi))

theorem refutes_scoped : refutesQ.form.scoped (fun i => i = 0 ∨ False) := by
  unfold refutesQ
  apply scoped_pred
  intros; exact Iff.rfl

def noShortTrace (n : Nat) : Form :=
  allV 0 ((depthForm n).imp (neg refutesQ.form))

theorem short_correct (n : Nat) (s : Str M) (v : Nat → M) :
    (noShortTrace n).eval s v ↔ ∀ u, Depth s n u → ¬ Refutes s u := by
  rw [noShortTrace,evAll]
  apply forall_congr'
  intro u
  change ((depthForm n).eval s (Function.update v 0 u) →
    ¬ refutesQ.form.eval s (Function.update v 0 u)) ↔ _
  rw [depth_correct,refutesQ.correct,Function.update_self]

theorem short_closed (n : Nat) : (noShortTrace n).Closed :=
  ⟨⟨⟨depth_scoped n _ (.inl rfl),refutes_scoped,trivial⟩,trivial⟩,trivial⟩

theorem short_pure (n : Nat) :
    PureForm (purify (noShortTrace n)) ∧ (purify (noShortTrace n)).Closed :=
  ⟨purify_pure _,purify_closed (short_closed n)⟩

theorem short_pure_correct {s : Str M} (h : Models s) (n : Nat) (v : Nat → M) :
    (purify (noShortTrace n)).eval s v ↔ ∀ u, Depth s n u → ¬ Refutes s u :=
  (eval_purify h.defined v _).trans (short_correct n s v)

/-- The individual bounds together exclude precisely the externally
    finite certificates, even when the model has additional trees. -/
theorem all_short_iff {s : Str M} (h : Models s) (v : Nat → M) :
    (∀ n, (purify (noShortTrace n)).eval s v) ↔
      ∀ u, Generated s u → ¬ Refutes s u := by
  constructor
  · intro a u hu
    obtain ⟨n,d⟩ := generated_iff_depth.mp hu
    exact (short_pure_correct h n v).mp (a n) u d
  · intro a n
    exact (short_pure_correct h n v).mpr
      (fun u d => a u (generated_iff_depth.mpr ⟨n,d⟩))

/-- Each external depth cutoff yields a finite derivation of a pure,
    closed formula. This does not infer a single proof with the cutoff
    quantified in the object language. -/
theorem each_bound (hn : ¬ Derives [] .bot) (n : Nat) :
    Proves PureZFC (purify (noShortTrace n)) := by
  apply (pure_iff _).mpr
  apply complete
  intro N _ r hr v
  apply (short_correct n r v).mpr
  rintro u d ⟨A,_,_,g⟩
  exact hn (certificate_derivation hr (generated_iff_depth.mpr ⟨n,d⟩) g)

end ZF.Code.Finite
