import ZF.TheoryClosure

/-!
# Internal unbounded recursion on the von Neumann natural numbers

A first-order functional step, with any fixed parameters, can have
outputs of unbounded rank. Replacement collects all levels from the
internally finite partial graphs. No external induction on a model's
elements is used.
-/
namespace ZF.Stage
open SetAx Function
variable {M : Type} {s : Str M}

theorem numbers (h : Models s) : ∃ N, ∀ i, s.mem i N ↔ Num s i := by
  obtain ⟨A,hA⟩ : ∃ A, Ind s A := h.infinity
  obtain ⟨N,hN⟩ := separate h numQ A (fun _ => s.zero)
  exact ⟨N,fun i => (hN i).trans ⟨And.right,fun hi => ⟨hi A hA,hi⟩⟩⟩

theorem succInj (h : Models s) {n m j : M} (hn : Succ s n j) (hm : Succ s m j) : n = m := by
  rcases (hm n).mp (succMem hn) with ha|ha
  · rcases (hn m).mp (succMem hm) with hb|hb
    · obtain ⟨U,hu⟩ := h.pairing n m
      have nu := (hu _).mpr (.inl rfl)
      have mu := (hu _).mpr (.inr rfl)
      obtain ⟨x,hx,hf⟩ := h.foundation U ⟨n,nu⟩
      rcases (hu x).mp hx with rfl|rfl
      · exact (hf _ hb mu).elim
      · exact (hf _ ha nu).elim
    · exact hb.symm
  · exact ha

/-- A sequence as a set of ordered pairs. Additional pairs with inputs
outside the domain are forbidden. -/
def Iterates (s : Str M) (a : M) (R : M → M → M → Prop) (f : M) :=
  (∀ t, s.mem t f → ∃ i x, Num s i ∧ t = s.pair i x) ∧
  (∀ i, Num s i → ∃ x, ∀ y, Graph s f i y ↔ y = x) ∧
  (∀ y, Graph s f s.zero y ↔ y = a) ∧
  (∀ i j x y, Num s i → Succ s i j → Graph s f i x → (Graph s f j y ↔ R i x y))

namespace Rec
variable (s : Str M)
def Path (R : M → M → M → Prop) (a n f : M) :=
  (∀ y, Graph s f s.zero y ↔ y = a) ∧
  ∀ i j, Succ s i j → Up s n j → (∃ x, Graph s f i x) ∧
    ∀ x, Graph s f i x → ∀ y, Graph s f j y ↔ R i x y

def Row (R : M → M → M → Prop) (a n x : M) := ∃ f, Path s R a n f ∧ Graph s f n x

def step (q : Form) (v : Nat → M) (i x y : M) :=
  q.eval s (update (update (update v 0 i) 1 x) 2 y)

def atG (f : Nat) (i : Term) (x : Nat) : Form :=
  .mem (.pair i (.var x)) (.var f)

/-- The step reads slots 5,6,7 in a partial path. Slots 0,1,2 are
reserved for the index, output and initial value. The graph is in 3. -/
def pathF (q : Form) : Form :=
  both (allV 5 (bic (atG 3 .zero 5) (e 5 2)))
    (allV 4 (allV 5 ((allV 6 (bic (m 6 4) (either (m 6 5) (e 6 5)))).imp
      ((either (e 4 0) (m 4 0)).imp
        (both (.ex 6 (atG 3 (.var 5) 6)) (allV 6 ((atG 3 (.var 5) 6).imp
          (allV 7 (bic (atG 3 (.var 4) 7) (shift 5 q))))))))))

def rowF (q : Form) (x : Nat) := Form.ex 3 (both (pathF q) (atG 3 (.var 0) x))
def uniqueF (q : Form) := Form.ex 1 (both (rowF q 1) (allV 4 ((rowF q 4).imp (e 4 1))))
def collectF (q : Form) := Form.ex 4 (both (rowF q 4) (.eq (.var 1) (.pair (.var 0) (.var 4))))

variable {s} {v : Nat → M}

theorem evPath (q : Form) : (pathF q).eval s v ↔
    Path s (step s q (dropV 5 v)) (v 2) (v 0) (v 3) := by
  have d (j i x y : M) :
      dropV 5 (update (update (update (update v 4 j) 5 i) 6 x) 7 y) =
      update (update (update (dropV 5 v) 0 i) 1 x) 2 y := by
    rw [drop_update 5 2 y,drop_update 5 1 x,drop_update 5 0 i,drop_fresh (show 4<5 by decide)]
  simp [pathF,atG,m,e,Form.eval,Term.eval,evBoth,evBic,evAll,evEither,evShift,d,
    Path,step,Graph,Succ,Up]
  intro _
  exact ⟨fun e i j => e j i,fun e j i => e i j⟩

theorem evRow (q : Form) (j : Nat) (hj : j ≠ 3) : (rowF q j).eval s v ↔
    Row s (step s q (dropV 5 v)) (v 2) (v 0) (v j) := by
  simp [rowF,Form.eval,evBoth,evPath,drop_fresh (show 3<5 by decide),atG,Term.eval,hj,Row,Graph]

theorem evUnique (q : Form) : (uniqueF q).eval s v ↔
    ∃! x, Row s (step s q (dropV 5 v)) (v 2) (v 0) x := by
  simp [uniqueF,Form.eval,evAll,evBoth,e,Term.eval,evRow q 1 (by decide),evRow q 4 (by decide),
    drop_fresh (show 4<5 by decide),drop_fresh (show 1<5 by decide),ExistsUnique]

theorem evCollect (q : Form) : (collectF q).eval s v ↔
    ∃ x, Row s (step s q (dropV 5 v)) (v 2) (v 0) x ∧ v 1 = s.pair (v 0) x := by
  simp [collectF,Form.eval,evBoth,Term.eval,evRow q 4 (by decide),drop_fresh (show 4<5 by decide)]

variable {R : M → M → M → Prop} {a n j : M}

theorem shortPath {f : M} (hj : Succ s n j) (hp : Path s R a j f) : Path s R a n f :=
  ⟨hp.1,fun i k hik hk => hp.2 i k hik (.inr (promote hj hk))⟩

theorem rowZero (h : Models s) (a : M) (R : M → M → M → Prop) :
    Row s R a s.zero a := by
  obtain ⟨f,hf,_⟩ := overwrite h s.zero s.zero a
  refine ⟨f,⟨hf,?_⟩,(hf _).mpr rfl⟩
  intro i k hi hk
  rcases hk with rfl|he
  · exact (h.empty i (succMem hi)).elim
  · exact (h.empty k he).elim

theorem uniqueZero (h : Models s) (a : M) (R : M → M → M → Prop) :
    ∃! x, Row s R a s.zero x := by
  refine ⟨a,rowZero h _ _,?_⟩
  rintro x ⟨f,hf,hx⟩
  exact (hf.1 x).mp hx

theorem rowSucc (h : Models s) {x y : M} (hn : Num s n) (hj : Succ s n j)
    (u : ∃! z, Row s R a n z) (hx : Row s R a n x) (hy : R n x y) (htot : ∃! z, R n x z) :
    Row s R a j y := by
  obtain ⟨f,hf,fx⟩ := hx
  obtain ⟨g,hg,he⟩ := overwrite h f j y
  obtain ⟨ht,hz,_⟩ := numGood h hn
  have keep (k : M) (hk : Up s n k) (w : M) : Graph s g k w ↔ Graph s f k w := by
    apply he
    intro eq
    have hmem := promote hj hk
    rw [eq] at hmem
    exact h.mem_irrefl _ hmem
  refine ⟨g,⟨fun w => (keep _ hz w).trans (hf.1 w),?_⟩,(hg _).mpr rfl⟩
  intro i k hi hk
  rcases hk with rfl|hk
  · have e := succInj h hi hj
    subst i
    refine ⟨⟨x,(keep n (.inl rfl) x).mpr fx⟩,?_⟩
    intro z hz' w
    have ez := u.unique (show Row s R a n z from ⟨f,hf,(keep n (.inl rfl) z).mp hz'⟩)
      (show Row s R a n x from ⟨f,hf,fx⟩)
    subst z
    rw [hg]
    exact ⟨fun e => e.symm ▸ hy,fun hw => htot.unique hw hy⟩
  · have hk' := ((hj k).mp hk).symm
    have hi' : Up s n i := .inr (strip ht hk' (succMem hi))
    obtain ⟨⟨u,hu⟩,heq⟩ := hf.2 i k hi hk'
    refine ⟨⟨u,(keep i hi' u).mpr hu⟩,fun z hz' w => ?_⟩
    exact (keep k hk' w).trans (heq z ((keep i hi' z).mp hz') w)

theorem uniqueSucc (h : Models s) (hn : Num s n) (hj : Succ s n j)
    (u : ∃! x, Row s R a n x) (ht : ∀ x, ∃! y, R n x y) :
    ∃! y, Row s R a j y := by
  obtain ⟨x,hx⟩ := u.exists
  obtain ⟨y,hy,hu⟩ := ht x
  refine ⟨y,rowSucc h hn hj u hx hy (ht x),?_⟩
  rintro z ⟨g,hg,gz⟩
  obtain ⟨⟨t,hg'⟩,heq⟩ := hg.2 n j hj (.inl rfl)
  have e : t = x := u.unique ⟨g,shortPath hj hg,hg'⟩ hx
  subst t
  exact hu z ((heq _ hg' z).mp gz)

def prep (v : Nat → M) (a : M) := update (padV v 5) 2 a

theorem unique (h : Models s) (a : M) (q : Form) (v : Nat → M)
    (ht : ∀ i, Num s i → ∀ x, ∃! y, step s q v i x y)
    (n : M) (hn : Num s n) : ∃! x, Row s (step s q v) a n x := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨B,hB⟩ := h.sep N (uniqueF q) (prep v a)
  have hb (i : M) : s.mem i B ↔ Num s i ∧ ∃! x, Row s (step s q v) a i x := by
    rw [hB,hN,evUnique,drop_fresh (show 0<5 by decide),prep,drop_fresh (show 2<5 by decide),drop_pad]
    simp
  have hi : Ind s B := by
    refine ⟨(hb _).mpr ⟨numZero s,uniqueZero h _ _⟩,?_⟩
    intro i hbi
    obtain ⟨ni,u⟩ := (hb i).mp hbi
    obtain ⟨k,hk⟩ := h.adjoin i i
    exact ⟨k,(hb k).mpr ⟨succNum h ni hk,uniqueSucc h ni hk u (ht i ni)⟩,hk⟩
  exact ((hb n).mp (hn B hi)).2

theorem iterateForm (h : Models s) (a : M) (q : Form) (v : Nat → M)
    (ht : ∀ i, Num s i → ∀ x, ∃! y, step s q v i x y) :
    ∃ f, Iterates s a (step s q v) f := by
  let R := step s q v
  have u := unique h a q v ht
  obtain ⟨N,hN⟩ := numbers h
  have ev (i y : M) : (collectF q).eval s (update (update (prep v a) 0 i) 1 y) ↔
      ∃ x, Row s R a i x ∧ y = s.pair i x := by
    rw [evCollect,drop_fresh (show 1<5 by decide),drop_fresh (show 0<5 by decide),
      prep,drop_fresh (show 2<5 by decide),drop_pad]
    simp [R]
  have val (i : M) (hi : s.mem i N) : ∃! y,
      (collectF q).eval s (update (update (prep v a) 0 i) 1 y) := by
    have ni := (hN i).mp hi
    obtain ⟨x,hx,_⟩ := u i ni
    refine ⟨s.pair i x,(ev i _).mpr ⟨x,hx,rfl⟩,fun y hy => ?_⟩
    obtain ⟨z,hz,rfl⟩ := (ev i y).mp hy
    exact congrArg (s.pair i) ((u i ni).unique hz hx)
  obtain ⟨f,hf⟩ := h.repl N (collectF q) (prep v a) val
  have eq (i x : M) (ni : Num s i) : Graph s f i x ↔ Row s R a i x := by
    rw [Graph,hf]
    constructor
    · rintro ⟨j,_,hj⟩
      obtain ⟨y,hy,he⟩ := (ev j _).mp hj
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp he
      exact hy
    · exact fun hx => ⟨i,(hN i).mpr ni,(ev _ _).mpr ⟨x,hx,rfl⟩⟩
  refine ⟨f,?_,?_,?_,?_⟩
  · intro t ht'
    obtain ⟨i,hi,he⟩ := (hf t).mp ht'
    obtain ⟨x,_,e⟩ := (ev _ _).mp he
    exact ⟨i,x,(hN _).mp hi,e⟩
  · intro i ni
    obtain ⟨x,hx,hu⟩ := u i ni
    exact ⟨x,fun y => (eq i y ni).trans ⟨hu y,fun he => he.symm ▸ hx⟩⟩
  · intro y
    have hz := rowZero h a R
    exact (eq _ _ (numZero s)).trans ⟨fun hy => (u _ (numZero s)).unique hy hz,fun e => e.symm ▸ hz⟩
  · intro i j x y ni hj hx
    rw [eq j y (succNum h ni hj)]
    have rx := (eq i x ni).mp hx
    constructor
    · rintro ⟨g,hg,gy⟩
      obtain ⟨⟨z,gz⟩,he⟩ := hg.2 i j hj (.inl rfl)
      have ez : z = x := (u i ni).unique ⟨g,shortPath hj hg,gz⟩ rx
      subst z
      exact (he _ gz _).mp gy
    · exact fun hy => rowSucc h ni hj (u i ni) rx hy (ht i ni x)

end Rec

/-- The certificate contains the first-order syntax of the step. -/
theorem iterate {r : Nat} {P : {X : Type} → Str X → (Nat → X) → Prop}
    (h : Models s) (a : M) (q : Relation r P) (v : Nat → M)
    (ht : ∀ i, Num s i → ∀ x, ∃! y, P s (update (update (update v 0 i) 1 x) 2 y)) :
    ∃ f, Iterates s a (fun i x y => P s (update (update (update v 0 i) 1 x) 2 y)) f := by
  have he : Rec.step s q.form v =
      fun i x y => P s (update (update (update v 0 i) 1 x) 2 y) := by
    funext i x y
    exact propext (q.correct _ _)
  rw [← he]
  apply Rec.iterateForm
  · exact h
  · rw [he]
    exact ht

end ZF.Stage
