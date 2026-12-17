import ZF.EmbedBase

/-!
The external Herbrand interpretation of the finite inference rules.
The semantics of the environment syntax is total. Different environment
trees with the same action need not have the same code.
-/

namespace ZF.Code
open Direct.DB

inductive EnvTree where
  | nil
  | put (k : Nat) (m : EnvTree)
  | lift (m : EnvTree)
  | inst (i : Nat)
  | delt (i : Nat)
  | rais

def EnvTree.run : EnvTree → Nat → Nat
  | .nil => fun _ => 0
  | .put k m => push k m.run
  | .lift m => Formula.up m.run
  | .inst i => push i id
  | .delt i => fun j => if j = i then 0 else j + 2
  | .rais => Nat.succ

variable {M : Type} (s : Str M)

def envCode : EnvTree → M
  | .nil => o s
  | .put k m => put s (numCode s k) (envCode m)
  | .lift m => lift s (envCode m)
  | .inst i => inst s (numCode s i)
  | .delt i => delt s (numCode s i)
  | .rais => rais s

def standard : Data M where
  env m := ∃ t, m = envCode s t
  num i := ∃ j, i = numCode s j
  fm p := ∃ q, p = fmCode s q
  ctx g := ∃ Γ, g = ctxCode s Γ
  has p g := ∃ q Γ, p = fmCode s q ∧ g = ctxCode s Γ ∧ q ∈ Γ
  sub g h := ∃ Γ Δ, g = ctxCode s Γ ∧ h = ctxCode s Δ ∧ ∀ p ∈ Γ, p ∈ Δ
  ap m i j := ∃ t a, m = envCode s t ∧ i = numCode s a ∧ j = numCode s (t.run a)
  ren m p q := ∃ t a, m = envCode s t ∧ p = fmCode s a ∧ q = fmCode s (a.rename t.run)
  rcs m g h := ∃ t Γ, m = envCode s t ∧ g = ctxCode s Γ ∧
    h = ctxCode s (Γ.map (Formula.rename t.run))
  strat m p := ∃ t q, m = envCode s t ∧ p = fmCode s q ∧ q.Strat t.run
  pr g p := ∃ Γ q, g = ctxCode s Γ ∧ p = fmCode s q ∧ Derives Γ q

variable {s} (h : Free s)
include h
namespace Free

theorem empty_ne (a b : M) : s.zero ≠ s.pair a b := Ne.symm (h.ne _ _)

theorem fm_inj : Function.Injective (fmCode s) := by
  intro p q e
  induction p generalizing q <;> cases q <;>
    simp only [fmCode,eqF,memF,impF,exF,o,one,two,three,su,c,
      h.inj,h.ne,h.empty_ne,false_and,and_true,true_and] at e
  all_goals first
    | rfl
    | exact congrArg₂ Formula.eq (h.num_inj e.1) (h.num_inj e.2)
    | exact congrArg₂ Formula.mem (h.num_inj e.1) (h.num_inj e.2)
    | rename_i ih jh a b; exact congrArg₂ Formula.imp (ih e.1) (jh e.2)
    | rename_i ih a; exact congrArg Formula.ex (ih e)

theorem ctx_inj : Function.Injective (ctxCode s) := by
  intro g k e
  induction g generalizing k with
  | nil =>
    cases k with
    | nil => rfl
    | cons => exact False.elim (h.ne _ _ e.symm)
  | cons p g ih =>
    cases k with
    | nil => exact False.elim (h.ne _ _ e)
    | cons q k =>
      have a := h.inj.mp (show s.pair (fmCode s p) (ctxCode s g) =
           s.pair (fmCode s q) (ctxCode s k) from e)
      exact congrArg₂ List.cons (h.fm_inj a.1) (ih a.2)

theorem env_inj : Function.Injective (envCode s) := by
  intro t u e
  induction t generalizing u <;> cases u <;>
    simp only [envCode,put,lift,inst,delt,rais,o,one,two,three,four,su,c,
      h.inj,h.ne,h.empty_ne,false_and,and_true,true_and] at e
  all_goals first
    | rfl
    | rename_i ih k b; exact congrArg₂ EnvTree.put (h.num_inj e.1) (ih e.2)
    | rename_i ih a; exact congrArg EnvTree.lift (ih e)
    | exact congrArg EnvTree.inst (h.num_inj e)
    | exact congrArg EnvTree.delt (h.num_inj e)

theorem cons_view {p g : M} {Γ : List Formula} (e : c s p g = ctxCode s Γ) :
    ∃ a Δ, Γ = a :: Δ ∧ p = fmCode s a ∧ g = ctxCode s Δ := by
  cases Γ with
  | nil => exact False.elim (h.ne _ _ e)
  | cons a Δ => exact ⟨a, Δ, rfl, h.inj.mp e⟩

theorem imp_view {p q : M} {r : Formula} (e : impF s p q = fmCode s r) :
    ∃ a b, r = .imp a b ∧ p = fmCode s a ∧ q = fmCode s b := by
  cases r <;> simp only [fmCode,eqF,memF,impF,exF,o,one,two,three,su,c,
      h.inj,h.ne,h.empty_ne,false_and,and_true,true_and] at e
  exact ⟨_,_,rfl,e⟩

theorem eq_view {i j : M} {r : Formula} (e : eqF s i j = fmCode s r) :
    ∃ a b, r = .eq a b ∧ i = numCode s a ∧ j = numCode s b := by
  cases r <;> simp only [fmCode,eqF,memF,impF,exF,o,one,two,three,su,c,
      h.inj,h.ne,h.empty_ne,false_and,true_and] at e
  exact ⟨_,_,rfl,e⟩

theorem ex_view {p : M} {r : Formula} (e : exF s p = fmCode s r) :
    ∃ a, r = .ex a ∧ p = fmCode s a := by
  cases r <;> simp only [fmCode,eqF,memF,impF,exF,o,one,two,three,su,c,
      h.inj,h.ne,false_and,and_true,true_and] at e
  exact ⟨_,rfl,e⟩

theorem lift_view {m : M} {t : EnvTree} (e : lift s m = envCode s t) :
    ∃ u, t = .lift u ∧ m = envCode s u := by
  cases t <;> simp only [envCode,put,lift,inst,delt,rais,o,one,two,three,four,su,c,
      h.inj,h.ne,h.empty_ne,false_and,and_true,true_and] at e
  exact ⟨_,rfl,e⟩

theorem put_view {k m : M} {t : EnvTree} (e : put s k m = envCode s t) :
    ∃ i u, t = .put i u ∧ k = numCode s i ∧ m = envCode s u := by
  cases t <;> simp only [envCode,put,lift,inst,delt,rais,o,one,two,three,four,su,c,
      h.inj,h.ne,h.empty_ne,false_and,true_and] at e
  exact ⟨_,_,rfl,e⟩

end Free
end ZF.Code
