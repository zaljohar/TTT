import Direct
/-!
Independent specification for the semantic and syntactic audit.
All project sources remain unchanged. This test imports the delivered library.
-/
namespace Contract

/-- Intrinsically typed variables come from a finite context.
No total assignment of types to object-language variable names is needed here. -/
inductive Wff (m : ℕ) : {k : ℕ} → (Fin k → Fin m) → Type where
  | eq {k : ℕ} {t : Fin k → Fin m} (i j : Fin k) (same : t i = t j) : Wff m t
  | elem {k : ℕ} {t : Fin k → Fin m} (i j : Fin k)
      (next : (t i).val + 1 = (t j).val) : Wff m t
  | neg {k : ℕ} {t : Fin k → Fin m} (p : Wff m t) : Wff m t
  | both {k : ℕ} {t : Fin k → Fin m} (p q : Wff m t) : Wff m t
  | all {k : ℕ} {t : Fin k → Fin m} (a : Fin m)
      (p : Wff m (Fin.cons a t : Fin (k+1) → Fin m)) : Wff m t

variable {m k : ℕ} {t : Fin k → Fin m}
abbrev Rel := ℕ → ℕ → Prop

/-- The new semantics uses actual finite positions of a selection. -/
def Wff.truth (A : Fin m → Fin m → Rel) :
    {k : ℕ} → {t : Fin k → Fin m} → Wff m t → (Fin k → ℕ) → Prop
  | _, _, .eq i j _, v => v i = v j
  | _, t, .elem i j _, v => A (t i) (t j) (v i) (v j)
  | _, _, .neg p, v => ¬ p.truth A v
  | _, _, .both p q, v => p.truth A v ∧ q.truth A v
  | _, _, .all _ p, v => ∀ a : ℕ, p.truth A (Fin.cons a v)


/-- Read the index backwards so extending a context leaves every old name intact. -/
def name (t : Fin k → Fin m) (i : Fin k) := Nat.pair (k - (i.val+1)) (t i).val

def tag (defaultPos : Fin m) (j : ℕ) : Fin m :=
  if h : (Nat.unpair j).2 < m then ⟨_,h⟩ else defaultPos

@[simp] theorem tag_name (a : Fin m) (t : Fin k → Fin m) (i : Fin k) :
    tag a (name t i) = t i := by
  simp [tag, name, (t i).isLt]

theorem name_inj (t : Fin k → Fin m) : Function.Injective (name t) := by
  intro i j e
  have h := (Nat.pair_eq_pair.mp e).1
  apply Fin.ext
  omega

theorem bind_env (t : Fin k → Fin m) (w : ℕ → ℕ) (a : Fin m) (x : ℕ) :
    Function.update w (Nat.pair k a.val) x ∘ name (Fin.cons a t : Fin (k+1) → Fin m) =
      (Fin.cons x (w ∘ name t) : Fin (k+1) → ℕ) := by
  funext i
  cases i using Fin.cases with
  | zero => change Function.update w (Nat.pair k a.val) x (Nat.pair (k+1-1) a.val) = x; simp
  | succ j =>
    have h : Nat.pair (k-(j.val+1)) (t j).val ≠ Nat.pair k a.val := by
      intro e
      have := (Nat.pair_eq_pair.mp e).1
      omega
    change Function.update w (Nat.pair k a.val) x (Nat.pair (k + 1 - (j.val + 1 + 1)) (t j).val) = w (Nat.pair (k - (j.val+1)) (t j).val)
    rw [Nat.add_sub_add_right, Function.update_of_ne h]

/-- This compiler does not use the project's de Bruijn compiler or its truth lemma.
The result works for every interpretation A, including deliberately bad ones. -/
theorem independent_compile (a : Fin m) (p : Wff m t) :
    ∃ q : Direct.Form, q.Strat (Fin.val ∘ tag a) ∧
      ∀ (A : Fin m → Fin m → Rel) (w : ℕ → ℕ),
        q.evalFin A (tag a) w ↔ p.truth A (w ∘ name t) := by
  induction p with
  | @eq k t i j e =>
    refine ⟨.eq (name t i) (name t j),?_,fun _ _ => Iff.rfl⟩
    simp only [Direct.Form.Strat,Function.comp_apply,tag_name,e]
  | @elem k t i j h =>
    refine ⟨.mem (name t i) (name t j),?_,?_⟩
    · simp only [Direct.Form.Strat,Function.comp_apply,tag_name,h]
    · intro A w
      simp only [Direct.Form.evalFin,Wff.truth,tag_name,Function.comp_apply]
  | neg p ih =>
    obtain ⟨q,h,e⟩ := ih
    refine ⟨.imp q .bot,⟨h,trivial⟩,fun A w => not_congr (e A w)⟩
  | both p q ih jh =>
    obtain ⟨u,hu,eu⟩ := ih
    obtain ⟨v,hv,ev⟩ := jh
    refine ⟨.imp (.imp u (.imp v .bot)) .bot,⟨⟨hu,hv,trivial⟩,trivial⟩,?_⟩
    intro A w
    simp only [Direct.Form.evalFin, Wff.truth, eu, ev]
    exact ⟨fun h => by by_contra he; exact h (fun hp hq => he ⟨hp,hq⟩),fun h f => f h.1 h.2⟩
  | @all k t b p ih =>
    obtain ⟨q,h,e⟩ := ih
    refine ⟨.imp (.ex (Nat.pair k b.val) (.imp q .bot)) .bot,⟨⟨h,trivial⟩,trivial⟩,?_⟩
    intro A w
    simp only [Direct.Form.evalFin, Wff.truth, e, bind_env]
    simp


/-- Adjacent extensionality and unique comprehension in each selected sequence.
The result type must be the successor in the sequence. -/
def Spec (A : Fin m → Fin m → Rel) : Prop :=
 (∀ i j : Fin m, i.val+1=j.val → ∀ y z, (∀ x, A i j x y ↔ A i j x z) → y=z) ∧
 (∀ (k : ℕ) (t : Fin k → Fin m) (p : Wff m t) (i : Fin k) (b : Fin m),
     (t i).val+1=b.val → ∀ v : Fin k → ℕ, ∃! y, ∀ x, A (t i) b x y ↔ p.truth A (Function.update v i x))

theorem bridge {A : Fin m → Fin m → Rel} (h : Direct.FiniteTTT m m A) : Spec A := by
  constructor
  · intro i j eq
    exact h.ext i j (Fin.lt_def.mpr (by omega))
  intro k t p i b e v
  obtain ⟨q,hq,he⟩ := independent_compile (t i) p
  let w := Function.extend (name t) v (fun _ => 0)
  have hw : w ∘ name t = v := funext fun z => (name_inj t).extend_apply v (fun _ => 0) z
  have hi : (tag (t i) (name t i)).val + 1 < m := by rw [tag_name,e];exact b.isLt
  obtain ⟨y,hy⟩ := h.comp m le_rfl id strictMono_id (tag (t i)) w q hq (name t i) hi
  have eq : (⟨_,hi⟩ : Fin m)=b := Fin.ext (by change (tag (t i) (name t i)).val + 1 = b.val; rw [tag_name];exact e)
  have hx : ∀ x, A (t i) b x y ↔ p.truth A (Function.update v i x) := by
    intro x
    have z := hy x
    simp only [id_eq, Function.id_comp, eq, he] at z
    rw [tag_name, Function.update_comp_eq_of_injective w (name_inj t), hw] at z
    exact z
  exact ⟨y,hx, fun z hz => h.ext _ _ (Fin.lt_def.mpr (by omega)) z y
     (fun x => (hz x).trans (hx x).symm)⟩

theorem const_truth (R : Rel) (p : Direct.Form) (t : ℕ → Fin m) (v : ℕ → ℕ) :
    p.evalFin (fun _ _ => R) t v ↔ p.holds R v := by
  induction p generalizing v with
  | bot | mem | eq => exact Iff.rfl
  | imp _ _ ih jh => exact imp_congr (ih v) (jh v)
  | ex i _ ih => exact exists_congr (fun x => ih (Function.update v i x))

theorem flat (R : Rel) (hR : Direct.NF R) (m : ℕ) : Spec (m:=m) (fun _ _ => R) := by
  apply bridge
  constructor
  · intro _ _ _; exact hR.ext
  intro d _ s _ t v p hp i _
  obtain ⟨y,hy⟩ := hR.comp v p ⟨Fin.val ∘ t,hp⟩ i
  exact ⟨y, fun x => (hy x).trans (const_truth R p (s ∘ t) _).symm⟩


open Direct.DB Direct.DB.Formula

/-- Independent exact reading of the two formula schemes over an arbitrary
relation. Neither statement assumes extensionality, comprehension or a model. -/
theorem ext_iff (R : Rel) (v : ℕ → ℕ) :
    extAxiom.holds R v ↔ ∀ y z, (∀ x, R x y ↔ R x z) → y = z := by
  simp only [extAxiom,holds_all,holds,holds_iffF,push]

theorem comp_iff (R : Rel) (p : Formula) (i : ℕ) (v : ℕ → ℕ) :
    (p.compAxiom i).holds R v ↔ ∃ y, ∀ x, R x y ↔ p.holds R (Function.update v i x) := by
  change (∃ y, (iffF (.mem 0 1) (p.rename (fun j => if j = i then 0 else j + 2))).all.holds R
      (push y v)) ↔ _
  apply exists_congr
  intro y
  rw [holds_all]
  apply forall_congr'
  intro x
  rw [holds_iffF, holds_rename]
  have h : (push x (push y v)) ∘ (fun j => if j = i then 0 else j + 2) = Function.update v i x := by
    funext j
    by_cases e : j = i
    · subst j; simp [push]
    · simp [push, e]
  rw [h]
  rfl

/-- A witness to the exact statement of page 1 in the new syntax. NF
is read both via finite type erasure and via the syntactic axiom schemes.
The consistency conclusion is rederived without invoking Model.consistent. -/
theorem audited :
    ∃ (E : ℕ → ℕ → Rel) (f : ℕ ≃ ℕ),
      (∀ (m : ℕ) (s : Fin m → ℕ), StrictMono s → Spec (fun i j => E (s i) (s j))) ∧
      (∀ i j x y, E (i+1) (j+1) (f x) (f y) ↔ E i j x y) ∧
      (∀ m, Spec (m:=m) (fun _ _ x y => E 0 1 x (f y))) ∧
      (∀ v, extAxiom.holds (fun x y => E 0 1 x (f y)) v ∧
        ∀ p : Formula, (∃ t, p.Strat t) → ∀ i, (p.compAxiom i).holds (fun x y => E 0 1 x (f y)) v) ∧
      ¬ Derives [] .bot := by
  obtain ⟨E,f,_,hf,hs,hn,hd,_⟩ := Direct.end_to_end
  refine ⟨E,f,fun m s h => bridge (hf m m s h),hs,flat _ hn,?_,?_⟩
  · intro v
    exact ⟨(ext_iff _ v).mpr hd.ext,
       fun p hp i => (comp_iff _ p i v).mpr (hd.comp v p hp i)⟩
  · intro proof
    exact proof.sound hd (fun _ => 0) (by simp)


/-- Concrete spaced selection from p.1. Output is at tier 5, the
quantifier at 7, and the parameter at 0 is below the comprehension variable. -/
def four : Fin 4 → ℕ := fun i => if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 5 else 7

theorem spaced :
    ∃ E : ℕ → ℕ → Rel, ∀ a c : ℕ, ∃! y, ∀ x : ℕ,
      E 2 5 x y ↔ ((E 0 2 a x ∧ E 2 5 x c) ∧ ¬ ∀ z, E 5 7 c z) := by
  obtain ⟨E,_,h,_⟩ := audited
  have hs : StrictMono four := by
    exact (show ∀ i j : Fin 4, i < j → four i < four j by decide)
  refine ⟨E,fun a c => ?_⟩
  let p : Wff 4 (id : Fin 4 → Fin 4) := .both
    (.both (.elem 0 1 rfl) (.elem 1 2 rfl)) (.neg (.all 3 (.elem 3 0 rfl)))
  let v : Fin 4 → ℕ := fun i => if i = 0 then a else if i = 2 then c else 0
  have e := (h 4 four hs).2 4 id p 1 2 rfl v
  exact e

def mixed : Formula := .imp (.ex (.mem 0 1)) (.ex (.mem 1 0))

/-- Sibling quantifiers reuse index 0 at two different types, forcing
their binder types below and above the type of the common parameter. -/
theorem mixed_ok : Derives [] (mixed.compAxiom 0) :=
  .comp mixed 0 ⟨fun _ => 1,⟨0,rfl⟩,⟨2,rfl⟩⟩

theorem no_triangle :
    ¬ ∃ t, (Direct.Form.imp (.mem 0 1) (.imp (.mem 1 2) (.mem 0 2))).Strat t := by
  simp only [Direct.Form.Strat]
  rintro ⟨t,h,k,j⟩
  omega

theorem no_diagonal : ¬ ∃ t, (Formula.mem 0 0).neg.Strat t := by
  simp [Formula.Strat,neg]

theorem no_flat_window :
    ¬ Direct.FiniteTTT 2 2 (fun _ _ (_ _ : ℕ) => False) := by
  intro h
  have bad := (bridge h).1 0 1 rfl 0 1 (fun _ => Iff.rfl)
  exact Nat.zero_ne_one bad


/-- The natural-deduction rules are strong enough to refute unrestricted
comprehension. This proof does not appeal to the existence of a model. -/
theorem allE {Γ : List Formula} {p : Formula} (i : ℕ) (d : Derives Γ p.all) :
    Derives Γ (p.inst i) := by
  apply Derives.raa
  apply Derives.impE (p:=p.neg.ex)
  · exact .weak (fun _ h => List.mem_cons_of_mem _ h) d
  · exact .exI (p:=p.neg) i (.hyp (List.mem_cons_self))

theorem contradiction {Γ : List Formula} (p : Formula) (d : Derives Γ (p.iffF p.neg)) :
    Derives Γ .bot := by
  apply Derives.impE d
  apply Derives.impI
  apply Derives.impI
  let Δ := (p.neg.imp p) :: (p.imp p.neg) :: Γ
  have n : Derives Δ p.neg := by
    apply Derives.impI
    have z : Derives (p :: Δ) p := .hyp List.mem_cons_self
    have u : Derives (p :: Δ) (p.imp p.neg) := .hyp (by simp [Δ])
    exact .impE (.impE u z) z
  exact .impE n (.impE (.hyp List.mem_cons_self) n)

def russell := ((Formula.mem 0 0).neg).compAxiom 0

theorem refute_bad_scheme : Derives [russell] .bot := by
  apply Derives.exE (p := (iffF (.mem 0 1) (.neg (.mem 0 0))).all)
    (Derives.hyp List.mem_cons_self)
  apply contradiction (.mem 0 0)
  exact allE (p := iffF (.mem 0 1) (.neg (.mem 0 0))) 0 (.hyp List.mem_cons_self)

theorem rejects_bad_scheme : ¬ Derives [] russell :=
  fun d => by
    obtain ⟨_,_,_,_,_,_,h⟩ := audited
    exact h (.cut d refute_bad_scheme)


/-- A relation may pass extensionality and still fail comprehension. -/
theorem eq_fails :
    (∀ y z : ℕ, (∀ x, x=y ↔ x=z) → y=z) ∧ ¬ Spec (m:=2) (fun _ _ => Eq) := by
  constructor
  · exact fun y _ h => (h y).mp rfl
  intro h
  let t : Fin 1 → Fin 2 := fun _ => 0
  obtain ⟨y,hy,_⟩ := h.2 1 t (.eq 0 0 rfl) 0 1 rfl (fun _ => 0)
  exact Nat.succ_ne_self y ((hy (y+1)).mpr rfl)

/-- Use integer type levels, including negative levels, in the independently
specified NF admissibility condition. -/
def signed (t : ℕ → ℤ) : Formula → Prop
  | .bot => True
  | .eq i j => t i = t j
  | .mem i j => t i + 1 = t j
  | .imp p q => signed t p ∧ signed t q
  | .ex p => ∃ a : ℤ, signed (fun i => Nat.casesOn i a t) p

/-- A single finite formula can be shifted to nonnegative levels even
if the assignment on unused variables is unbounded below. -/
theorem shift_up (p : Formula) (t : ℕ → ℤ) (h : signed t p) :
    ∃ n : ℕ, ∀ c : ℕ, n ≤ c → p.Strat (fun j => (t j + c).toNat) := by
  induction p generalizing t with
  | bot => exact ⟨0,fun _ _ => trivial⟩
  | eq i j =>
    change t i = t j at h
    refine ⟨0,fun _ _ => ?_⟩
    simp [Strat,h]
  | mem i j =>
    change t i + 1 = t j at h
    refine ⟨(-t i).toNat, fun c hc => ?_⟩
    simp only [Strat]
    omega
  | imp p q ih jh =>
    obtain ⟨u,hu⟩ := ih t h.1
    obtain ⟨v,hv⟩ := jh t h.2
    exact ⟨max u v, fun c hc => ⟨hu c (by omega),hv c (by omega)⟩⟩
  | ex p ih =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨n,hn⟩ := ih _ ha
    refine ⟨n,fun c hc => ⟨(a+c).toNat,?_⟩⟩
    have e : push (a+c).toNat (fun j => (t j + c).toNat) =
        fun j => ((Nat.casesOn j a t : ℤ) + c).toNat := by funext j; cases j <;> rfl
    rw [e]
    exact hn c hc

theorem of_signed (p : Formula) (i : ℕ) (t : ℕ → ℤ) (hp : signed t p) :
    Derives [] (p.compAxiom i) := by
  obtain ⟨n,hn⟩ := shift_up p t hp
  exact Derives.comp p i ⟨_,hn n le_rfl⟩


theorem signed_of_nat (p : Formula) (t : ℕ → ℕ) (h : p.Strat t) :
    signed (fun i => t i) p := by
  induction p generalizing t with
  | bot => trivial
  | eq i j =>
    change t i = t j at h
    exact congrArg (fun a : ℕ => (a : ℤ)) h
  | mem i j =>
    change t j = t i + 1 at h
    simp only [signed]
    omega
  | imp _ _ ih jh => exact ⟨ih t h.1,jh t h.2⟩
  | ex p ih =>
    obtain ⟨a,ha⟩ := h
    refine ⟨a,?_⟩
    have e : (fun i => Nat.casesOn i (a : ℤ) (fun j => (t j : ℤ))) =
        fun i => ((push a t i : ℕ) : ℤ) := by funext i; cases i <;> rfl
    rw [e]
    exact ih _ ha

theorem strat_iff_signed (p : Formula) : (∃ t, p.Strat t) ↔ ∃ t, signed t p := by
  constructor
  · rintro ⟨t,h⟩; exact ⟨_,signed_of_nat p t h⟩
  · rintro ⟨t,h⟩
    obtain ⟨n,hn⟩ := shift_up p t h
    exact ⟨_,hn n le_rfl⟩

/-- Ordinary universal introduction follows with the expected freshness
condition. The extra assumption in the inner context is raised. -/
theorem allI {Γ : List Formula} {p : Formula} (h : Derives (Γ.map raise) p) :
    Derives Γ p.all := by
  apply Derives.impI
  apply Derives.exE (p:=p.neg) (Derives.hyp List.mem_cons_self)
  apply Derives.impE (p:=p) (Derives.hyp List.mem_cons_self)
  exact Derives.weak (fun _ hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) h

theorem leibniz_under_binder :
    Derives [.eq 2 3,.ex (.mem 0 3)] (.ex (.mem 0 4)) :=
  Derives.replace (i:=2) (j:=3) (.ex (.mem 0 1)) (.hyp List.mem_cons_self)
    (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))


/-- Biconditional for the entire NF axiom set on any candidate relation.
Right side quantifies over every parameter assignment and signed typing. -/
theorem nf_iff (R : Rel) :
    Model R ↔ ∀ v, extAxiom.holds R v ∧
       ∀ p : Formula, (∃ t, signed t p) → ∀ i, (p.compAxiom i).holds R v := by
  constructor
  · intro h v
    exact ⟨(ext_iff _ _).mpr h.ext, fun p hp i => (comp_iff _ _ _ _).mpr
      (h.comp v p ((strat_iff_signed p).mpr hp) i)⟩
  · intro h
    exact ⟨(ext_iff _ _).mp (h (fun _ => 0)).1,
       fun v p hp i => (comp_iff _ _ _ _).mp ((h v).2 p ((strat_iff_signed p).mp hp) i)⟩

/-- The existence of a universal set forces an element that contains
itself. Hence stratification is a restriction on the *scheme* and not a
ban on self-membership in ordinary first-order statements. -/
theorem diagonal_possible (R : Rel) (h : Model R) : ∃ x, R x x := by
  obtain ⟨y,hy⟩ := h.comp (fun _ => 0) (.eq 0 0) ⟨fun _ => 0,rfl⟩ 0
  exact ⟨y,(hy y).mpr rfl⟩

theorem no_collapse : ¬ Derives [] (.eq 0 1) := by
  intro d
  obtain ⟨_,_,_,_,_,_,hd,_⟩ := Direct.end_to_end
  exact Nat.zero_ne_one (d.sound hd id (by simp))

#print axioms independent_compile
#print axioms bridge
#print axioms flat
#print axioms audited
#print axioms spaced
#print axioms mixed_ok
#print axioms no_triangle
#print axioms no_diagonal
#print axioms no_flat_window
#print axioms eq_fails
#print axioms ext_iff
#print axioms comp_iff
#print axioms strat_iff_signed
#print axioms of_signed
#print axioms nf_iff
#print axioms Direct.DB.Derives.sound
#print axioms allI
#print axioms allE
#print axioms leibniz_under_binder
#print axioms refute_bad_scheme
#print axioms rejects_bad_scheme
#print axioms diagonal_possible
#print axioms no_collapse

end Contract

