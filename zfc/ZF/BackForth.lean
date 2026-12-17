import ZF.BackForthBase
import ZF.TheoryPure

/-!
# Internal back and forth by simultaneous extension

At each index we extend a member of the given family to cover every eligible
point of that time, first on the left and then on the right. A choice graph
on the power set of the family determines a unique continuation. Replacement
forms the sequence on the model's own natural numbers, and Separation gives
the final graph inside the union of the supplied family.
-/
namespace ZF.BackForth
open Stage
variable {M : Type} (s : Str M)

def Selector (F K : M) :=
  ∀ A, Sub s A F → (∃ f, s.mem f A) →
    ∃ g, s.mem g A ∧ ∀ z, Graph s K A z ↔ z = g

def Candidates (F X Y T i f A : M) :=
  ∀ g, s.mem g A ↔ Extends s F X Y T i f g

/-- Outside the prescribed family the identity makes the step total. -/
def Step (F X Y T K i f g : M) :=
  (s.mem f F ∧ ∃ A, Candidates s F X Y T i f A ∧ Graph s K A g) ∨
  (¬ s.mem f F ∧ g = f)

def stepForm : Relation 8 (fun {_} r v =>
    Step r (v 3) (v 4) (v 5) (v 6) (v 7) (v 0) (v 1) (v 2)) := by reify_fo

def Chain (F Q n : M) :=
  Num s n ∧ ∀ g, Graph s Q n g →
    s.mem g F ∧ ∀ i f, s.mem i n → Graph s Q i f → Sub s f g

def chainForm : Relation 3 (fun {_} r v => Chain r (v 1) (v 2) (v 0)) := by reify_fo

variable {s} {F X Y P T K Q : M}

theorem selector (h : Models s) (F : M) : ∃ K, Selector s F K := by
  obtain ⟨W,hw⟩ := h.power F
  obtain ⟨K,hK⟩ := h.choice W
  exact ⟨K,fun A ha hn => hK A ((hw _).mpr ha) hn⟩

theorem select (h : Models s) (ext : Extensions s F X Y T) (sel : Selector s F K)
    {i f : M} (ni : Num s i) (hf : s.mem f F) :
    ∃ g, Extends s F X Y T i f g ∧ ∀ z, Step s F X Y T K i f z ↔ z = g := by
  obtain ⟨A,hA⟩ : ∃ A, ∀ g, s.mem g A ↔ s.mem g F ∧ Extends s F X Y T i f g := by
    separate_fo h
  have ca : Candidates s F X Y T i f A :=
    fun g => (hA g).trans ⟨And.right,fun hg => ⟨hg.1,hg⟩⟩
  obtain ⟨w,hw⟩ := ext i ni f hf
  obtain ⟨g,hg,hr⟩ := sel A (fun z hz => ((ca _).mp hz).1) ⟨w,(ca _).mpr hw⟩
  refine ⟨g,(ca _).mp hg,fun z => ?_⟩
  constructor
  · rintro (⟨_,B,hB,hz⟩|⟨hn,_⟩)
    · have e := h.ext (a := B) (b := A) fun y => (hB y).trans (ca y).symm
      subst B
      exact (hr z).mp hz
    · exact (hn hf).elim
  · exact fun e => .inl ⟨hf,A,ca,(hr _).mpr e⟩

theorem steps (h : Models s) (ext : Extensions s F X Y T) (sel : Selector s F K)
    (i : M) (ni : Num s i) (f : M) : ∃! g, Step s F X Y T K i f g := by
  by_cases hf : s.mem f F
  · obtain ⟨g,_,hg⟩ := select h ext sel ni hf
    exact ⟨g,(hg _).mpr rfl,fun z hz => (hg z).mp hz⟩
  · refine ⟨f,.inr ⟨hf,rfl⟩,?_⟩
    rintro z (⟨ht,_⟩|⟨_,rfl⟩)
    · exact (hf ht).elim
    · rfl

theorem sequence (h : Models s) (ext : Extensions s F X Y T) (sel : Selector s F K)
    (P : M) : ∃ Q, Iterates s P (Step s F X Y T K) Q := by
  let v : Nat → M
    | 3 => F
    | 4 => X
    | 5 => Y
    | 6 => T
    | _ => K
  exact iterate h P stepForm v (steps h ext sel)

section
variable (h : Models s) (hp : s.mem P F) (ext : Extensions s F X Y T)
   (sel : Selector s F K) (it : Iterates s P (Step s F X Y T K) Q)
include it

theorem row {i : M} (ni : Num s i) : ∃ g, Graph s Q i g := by
  obtain ⟨g,hg⟩ := it.2.1 _ ni
  exact ⟨g,(hg _).mpr rfl⟩

theorem unique {i f g : M} (ni : Num s i) (hf : Graph s Q i f) (hg : Graph s Q i g) :
    f = g := by
  obtain ⟨w,hw⟩ := it.2.1 _ ni
  exact ((hw _).mp hf).trans ((hw _).mp hg).symm

include h ext sel in
theorem next {i j f g : M} (ni : Num s i) (succ : Succ s i j)
    (hf : s.mem f F) (rf : Graph s Q i f) (rg : Graph s Q j g) :
    Extends s F X Y T i f g := by
  obtain ⟨z,hz,hu⟩ := select h ext sel ni hf
  have eg := (hu _).mp ((it.2.2.2 _ _ _ _ ni succ rf).mp rg)
  exact eg.symm ▸ hz

include h hp ext sel

theorem chains (n : M) (hn : Num s n) : Chain s F Q n := by
  have base : Chain s F Q s.zero := by
    refine ⟨numZero s,?_⟩
    intro g hg
    obtain rfl := (it.2.2.1 _).mp hg
    exact ⟨hp,fun i _ hi => (h.empty i hi).elim⟩
  have advance (k j : M) (succ : Succ s k j) (hk : Chain s F Q k) : Chain s F Q j := by
    refine ⟨succNum h hk.1 succ,?_⟩
    intro g hg
    obtain ⟨f,hf⟩ := row it hk.1
    obtain ⟨hfF,lower⟩ := hk.2 f hf
    have edge := next h ext sel it hk.1 succ hfF hf hg
    refine ⟨edge.1,?_⟩
    intro i a hi ha p hpa
    apply edge.2.1 p
    rcases (succ _).mp hi with hi|rfl
    · exact lower _ _ hi ha _ hpa
    · exact (unique it hk.1 ha hf) ▸ hpa
  exact numInd h chainForm (fun i => if i = 1 then F else Q) base advance n hn

theorem cover_time {i : M} (ni : Num s i) :
    ∃ j g, Num s j ∧ Graph s Q j g ∧
      (∀ x, s.mem x X → Graph s T i x → ∃ y, s.mem y Y ∧ Graph s g x y) ∧
      (∀ y, s.mem y Y → Graph s T i y → ∃ x, s.mem x X ∧ Graph s g x y) := by
  obtain ⟨j,succ⟩ := h.adjoin i i
  have nj := succNum h ni succ
  obtain ⟨f,hf⟩ := row it ni
  obtain ⟨g,hg⟩ := row it nj
  have hfF := ((chains h hp ext sel it i ni).2 f hf).1
  exact ⟨j,g,nj,hg,(next h ext sel it ni succ hfF hf hg).2.2⟩

theorem common {p q i j f g : M} (ni : Num s i) (nj : Num s j)
    (rf : Graph s Q i f) (rg : Graph s Q j g) (pf : s.mem p f) (qg : s.mem q g) :
    ∃ a, s.mem a F ∧ s.mem p a ∧ s.mem q a := by
  obtain ⟨hf,subf⟩ := (chains h hp ext sel it i ni).2 f rf
  obtain ⟨hg,subg⟩ := (chains h hp ext sel it j nj).2 g rg
  rcases comparable h ni nj with (rfl|hij)|hji
  · exact ⟨g,hg,(unique it ni rf rg) ▸ pf,qg⟩
  · exact ⟨g,hg,subg i f hij rf p pf,qg⟩
  · exact ⟨f,hf,pf,subf j g hji rg q qg⟩

theorem join_sequence (hx : Times s T X) (hy : Times s T Y) : ∃ g, Total s F X Y P g := by
  obtain ⟨U,hU⟩ := h.union F
  obtain ⟨g,hg⟩ : ∃ g, ∀ p, s.mem p g ↔ s.mem p U ∧
      ∃ i f, Num s i ∧ Graph s Q i f ∧ s.mem p f := by separate_fo h
  have union_rule (p : M) : s.mem p g ↔ ∃ i f, Num s i ∧ Graph s Q i f ∧ s.mem p f := by
    refine (hg p).trans ⟨And.right,?_⟩
    rintro ⟨i,f,ni,rf,pf⟩
    have hf := ((chains h hp ext sel it i ni).2 f rf).1
    exact ⟨(hU p).mpr ⟨f,hf,pf⟩,i,f,ni,rf,pf⟩
  refine ⟨g,?_,?_,?_,?_⟩
  · exact fun p hpf => (union_rule _).mpr ⟨_,P,numZero s,(it.2.2.1 _).mpr rfl,hpf⟩
  · intro x xX
    obtain ⟨i,ni,ti⟩ := hx x xX
    obtain ⟨j,f,nj,rf,l,_⟩ := cover_time h hp ext sel it ni
    obtain ⟨y,yY,e⟩ := l x xX ti
    exact ⟨y,yY,(union_rule _).mpr ⟨j,f,nj,rf,e⟩⟩
  · intro y yY
    obtain ⟨i,ni,ti⟩ := hy y yY
    obtain ⟨j,f,nj,rf,_,r⟩ := cover_time h hp ext sel it ni
    obtain ⟨x,xX,e⟩ := r y yY ti
    exact ⟨x,xX,(union_rule _).mpr ⟨j,f,nj,rf,e⟩⟩
  · intro p q pg qg
    obtain ⟨i,f,ni,rf,pf⟩ := (union_rule p).mp pg
    obtain ⟨j,k,nj,rk,qk⟩ := (union_rule q).mp qg
    exact common h hp ext sel it ni nj rf rk pf qk

end

theorem expand (h : Models s) (hp : s.mem P F) (hx : Times s T X) (hy : Times s T Y)
    (he : Extensions s F X Y T) : ∃ g, Total s F X Y P g := by
  obtain ⟨K,hK⟩ := selector h F
  obtain ⟨Q,hQ⟩ := sequence h he hK P
  exact join_sequence h hp he hK hQ hx hy

theorem sentence_closed : sentence.form.Closed := by check_fo_closed

theorem closed : (purify sentence.form).Closed := purify_closed sentence_closed

theorem pure_back_and_forth : Proves PureZFC (purify sentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro A _ r hr v
  exact (sentence.correct _ v).mpr (fun _ _ _ _ _ hp hx hy he => expand hr hp hx hy he)

end ZF.BackForth
