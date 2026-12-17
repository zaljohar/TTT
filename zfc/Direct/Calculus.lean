import Direct.Binders

/-!
# A syntactic consistency corollary

`Derives` is a classical natural-deduction calculus for the pure language
of equality and membership. Variables are its only terms. The quantifier
elimination rule raises all outer indices under a fresh binder. The two
NF axiom constructors are syntactic formula schemes. Neither constructor
mentions models, satisfaction, or the graph construction.

The concluding result is relative to this explicitly given calculus. Its
proof uses soundness only, with no appeal to completeness.
-/
namespace Direct.DB
universe u
variable {M : Type u} {R : M → M → Prop}

namespace Formula

/-- Extension of a substitution under a new binder. -/
def up (ρ : ℕ → ℕ) : ℕ → ℕ := push 0 (fun i => ρ i + 1)

/-- Simultaneous capture-free substitution of variables for free variables. -/
def rename (ρ : ℕ → ℕ) : Formula → Formula
  | .bot => .bot
  | .eq i j => .eq (ρ i) (ρ j)
  | .mem i j => .mem (ρ i) (ρ j)
  | .imp p q => .imp (p.rename ρ) (q.rename ρ)
  | .ex p => .ex (p.rename (up ρ))

def raise (p : Formula) := p.rename Nat.succ
def inst (p : Formula) (i : ℕ) := p.rename (push i id)
def neg (p : Formula) := p.imp .bot
def all (p : Formula) := (p.neg.ex).neg
def conj (p q : Formula) := (p.imp q.neg).neg
def iffF (p q : Formula) := (p.imp q).conj (q.imp p)

/-- ∀ y, ∀ z, ((∀ x, x ∈ y ↔ x ∈ z) → y = z). -/
def extAxiom : Formula :=
  all (all (imp (all (iffF (.mem 0 2) (.mem 0 1))) (.eq 1 0)))

/-- ∃ y, ∀ x, x ∈ y ↔ p[x/i]. The bound set y is fresh.
All parameters other than the comprehension variable are shifted by two. -/
def compAxiom (p : Formula) (i : ℕ) : Formula :=
  ex (all (iffF (.mem 0 1) (p.rename (fun j => if j = i then 0 else j + 2))))

theorem holds_rename (p : Formula) (ρ : ℕ → ℕ) (v : ℕ → M) :
    (p.rename ρ).holds R v ↔ p.holds R (v ∘ ρ) := by
  induction p generalizing ρ v with
  | bot | eq | mem => exact Iff.rfl
  | imp p q ih jh => exact imp_congr (ih ρ v) (jh ρ v)
  | ex p ih =>
    simp only [rename, holds]
    apply exists_congr
    intro x
    have e : (push x v) ∘ up ρ = push x (v ∘ ρ) := by
      funext i
      cases i <;> rfl
    rw [ih, e]

theorem holds_raise (p : Formula) (v : ℕ → M) (x : M) :
    p.raise.holds R (push x v) ↔ p.holds R v := by
  unfold raise
  rw [holds_rename]
  rfl

theorem holds_inst (p : Formula) (i : ℕ) (v : ℕ → M) :
    (p.inst i).holds R v ↔ p.holds R (push (v i) v) := by
  have e : v ∘ push i id = push (v i) v := by
    funext j
    cases j <;> rfl
  rw [inst, holds_rename, e]

theorem holds_all (p : Formula) (v : ℕ → M) :
    p.all.holds R v ↔ ∀ x, p.holds R (push x v) := by
  change (¬ ∃ x, ¬ p.holds R (push x v)) ↔ _
  simp

theorem holds_iffF (p q : Formula) (v : ℕ → M) :
    (p.iffF q).holds R v ↔ (p.holds R v ↔ q.holds R v) := by
  change (¬ ((p.holds R v → q.holds R v) → ¬ (q.holds R v → p.holds R v))) ↔ _
  simp [iff_iff_implies_and_implies]

theorem holds_extAxiom (h : Model R) (v : ℕ → M) : extAxiom.holds R v := by
  apply (holds_all _ _).mpr
  intro y
  apply (holds_all _ _).mpr
  intro z
  intro h0
  apply h.ext y z
  intro x
  exact (holds_iffF _ _ _).mp ((holds_all _ _).mp h0 x)

theorem holds_compAxiom (h : Model R) (v : ℕ → M) (p : Formula)
    (hp : ∃ t, p.Strat t) (i : ℕ) : (p.compAxiom i).holds R v := by
  obtain ⟨y,hy⟩ := h.comp v p hp i
  refine ⟨y, (holds_all _ _).mpr ?_⟩
  intro x
  apply (holds_iffF _ _ _).mpr
  have e : (push x (push y v)) ∘ (fun j => if j = i then 0 else j+2) = Function.update v i x := by
    funext j
    by_cases he : j = i
    · subst j; simp [push]
    · simp [he, Function.update_of_ne he, push]
  rw [holds_rename, e]
  exact hy x

end Formula

/-- Finite classical natural deductions with the two NF axiom schemes.
The premise with the fresh index zero in `exE` includes only raised
hypotheses and the newly assumed body. -/
inductive Derives : List Formula → Formula → Prop where
  | hyp {Γ p} : p ∈ Γ → Derives Γ p
  | weak {Γ Δ p} : (∀ a ∈ Γ, a ∈ Δ) → Derives Γ p → Derives Δ p
  | subst {Γ p} (ρ : ℕ → ℕ) : Derives Γ p →
      Derives (Γ.map (Formula.rename ρ)) (p.rename ρ)
  | cut {Γ p q} : Derives Γ p → Derives (p :: Γ) q → Derives Γ q
  | absurd {Γ p} : Derives Γ .bot → Derives Γ p
  | raa {Γ p} : Derives (p.neg :: Γ) .bot → Derives Γ p
  | impI {Γ p q} : Derives (p :: Γ) q → Derives Γ (.imp p q)
  | impE {Γ p q} : Derives Γ (.imp p q) → Derives Γ p → Derives Γ q
  | exI {Γ} {p : Formula} (i : ℕ) : Derives Γ (p.inst i) → Derives Γ (.ex p)
  | exE {Γ p q} : Derives Γ (.ex p) →
      Derives (p :: Γ.map Formula.raise) q.raise → Derives Γ q
  | refl {Γ} (i : ℕ) : Derives Γ (.eq i i)
  | replace {Γ i j} (p : Formula) : Derives Γ (.eq i j) →
      Derives Γ (p.inst i) → Derives Γ (p.inst j)
  | ext {Γ} : Derives Γ Formula.extAxiom
  | comp {Γ} (p : Formula) (i : ℕ) : (∃ t, p.Strat t) → Derives Γ (p.compAxiom i)

/-- Every derivable sequent is true under every assignment satisfying its
hypotheses in every model of NF. -/
theorem Derives.sound {Γ : List Formula} {p : Formula} (d : Derives Γ p)
    (h : Model R) (v : ℕ → M) (hv : ∀ a ∈ Γ, Formula.holds R v a) :
    p.holds R v := by
  induction d generalizing v with
  | hyp ha => exact hv _ ha
  | weak hsub _ ih => exact ih v (fun a ha => hv _ (hsub a ha))
  | subst ρ _ ih =>
    apply (Formula.holds_rename _ _ _).mpr
    exact ih (v ∘ ρ) (fun a ha => (a.holds_rename _ _).mp (hv _ (List.mem_map_of_mem ha)))
  | cut _ _ ih jh =>
    apply jh v
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hm
    · exact ih v hv
    · exact hv a hm
  | absurd _ ih => exact False.elim (ih v hv)
  | raa _ ih =>
    by_contra hn
    apply ih v
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hm
    · exact hn
    · exact hv a hm
  | impI _ ih =>
    intro hp
    apply ih v
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hm
    · exact hp
    · exact hv a hm
  | impE _ _ ih jh => exact ih v hv (jh v hv)
  | exI i _ ih => exact ⟨v i, (Formula.holds_inst _ _ _).mp (ih v hv)⟩
  | exE _ _ ih jh =>
    obtain ⟨x,hx⟩ := ih v hv
    apply (Formula.holds_raise _ _ x).mp
    apply jh (push x v)
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hm
    · exact hx
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      exact (b.holds_raise v x).mpr (hv b hb)
  | refl i => exact Eq.refl (v i)
  | @replace _ i j a _ _ ih jh =>
    have eq : v i = v j := ih v hv
    have hi := (a.holds_inst i v).mp (jh v hv)
    rw [eq] at hi
    exact (a.holds_inst j v).mpr hi
  | ext => exact Formula.holds_extAxiom h v
  | comp a i ha => exact Formula.holds_compAxiom h v a ha i

/-- As a check on the syntax, universal-set existence has a formal proof. -/
theorem universal_set_deduction :
    Derives [] ((Formula.eq 0 0).compAxiom 0) :=
  Derives.comp _ _ ⟨fun _ => 0, rfl⟩

/-- A nonempty model excludes any derivation of false from no hypotheses. -/
theorem Model.consistent [Nonempty M] (h : Model R) : ¬ Derives [] .bot := by
  intro d
  exact d.sound h (fun _ => Classical.choice ‹Nonempty M›) (fun _ ha => by cases ha)

end Direct.DB
