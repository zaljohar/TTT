import ZF.UltraMax

/-! Internal proper filters and their maximal extensions. Directedness is
equivalent to closure under binary intersections by upward closure. -/
namespace ZF.Ultra
open TreeRec
variable {M : Type} (s : Str M)

def Proper (I f : M) :=
  s.mem I f ∧
  (∀ A, s.mem A f → Sub s A I) ∧
  (∀ A, s.mem A f → Inh s A) ∧
  (∀ A B, s.mem A f → Sub s A B → Sub s B I → s.mem B f) ∧
  (∀ A B, s.mem A f → s.mem B f → ∃ C, s.mem C f ∧ Sub s C A ∧ Sub s C B)

def Complement (I A B : M) := ∀ x, s.mem x B ↔ s.mem x I ∧ ¬ s.mem x A

def IsUltra (I u : M) :=
  Proper s I u ∧
  ∀ A, Sub s A I → s.mem A u ∨ ∃ B, s.mem B u ∧ Complement s I A B

def Positive (f A : M) :=
  ∀ B, s.mem B f → ∃ x, s.mem x B ∧ s.mem x A

def With (I f A B : M) :=
  Sub s B I ∧ ∃ C, s.mem C f ∧ ∀ x, s.mem x C → s.mem x A → s.mem x B

def Extension : Prop :=
  ∀ I f, Proper s I f → ∃ u, IsUltra s I u ∧ Sub s f u

variable {s} {I f A B K C u : M}

theorem intersection (h : Models s) (A B : M) :
    ∃ D, ∀ x, s.mem x D ↔ s.mem x A ∧ s.mem x B := by separate_fo h

theorem Proper.meet (h : Models s) (pf : Proper s I f)
    (ha : s.mem A f) (hb : s.mem B f) :
    ∃ D, s.mem D f ∧ ∀ x, s.mem x D ↔ s.mem x A ∧ s.mem x B := by
  obtain ⟨D,hd⟩ := intersection h A B
  obtain ⟨E,he,ea,eb⟩ := pf.2.2.2.2 A B ha hb
  exact ⟨D,pf.2.2.2.1 _ _ he
    (fun x hx => (hd x).mpr ⟨ea _ hx,eb _ hx⟩)
    (fun x hx => pf.2.1 _ ha _ ((hd _).mp hx).1),hd⟩

/-- The decision between a subset and its complement is exclusive. -/
theorem IsUltra.complement (hu : IsUltra s I u) (ha : Sub s A I) (hb : Complement s I A B) :
    s.mem B u ↔ ¬ s.mem A u := by
  constructor
  · intro hB hA
    obtain ⟨D,hd,da,db⟩ := hu.1.2.2.2.2 _ _ hA hB
    obtain ⟨x,hx⟩ := hu.1.2.2.1 _ hd
    exact ((hb _).mp (db _ hx)).2 (da _ hx)
  · intro h
    obtain ⟨D,hD,hd⟩ := (hu.2 _ ha).resolve_left h
    have eq : ∀ x, s.mem x D ↔ s.mem x B := fun x => (hd _).trans (hb _).symm
    exact hu.1.2.2.2.1 _ _ hD (fun _ => (eq _).mp) (fun x hx => ((hb x).mp hx).1)

/-- The union of a nonempty chain of extensions of f is an extension.
The quantifier over the chain is an object quantifier. -/
theorem closed_extensions
    (hk : ∀ g, s.mem g K ↔ Proper s I g ∧ Sub s f g) : ClosedUnderUnions s K := by
  intro C u hc hi chain hj
  have one (g) (hg : s.mem g C) := (hk g).mp (hc _ hg)
  obtain ⟨g,hg⟩ := hi
  refine (hk u).mpr ⟨⟨le_union hj hg _ (one _ hg).1.1,?_,?_,?_,?_⟩,
    trans (one _ hg).2 (le_union hj hg)⟩
  · intro A ha
    obtain ⟨r,hr,hra⟩ := (hj A).mp ha
    exact (one _ hr).1.2.1 A hra
  · intro A ha
    obtain ⟨r,hr,hra⟩ := (hj A).mp ha
    exact (one _ hr).1.2.2.1 A hra
  · intro A B ha ab bi
    obtain ⟨r,hr,hra⟩ := (hj A).mp ha
    exact le_union hj hr _ ((one _ hr).1.2.2.2.1 _ _ hra ab bi)
  · intro A B ha hb
    obtain ⟨r,hr,hra⟩ := (hj A).mp ha
    obtain ⟨t,ht,htb⟩ := (hj B).mp hb
    have ex : ∃ p, s.mem p C ∧ s.mem A p ∧ s.mem B p := by
      rcases chain _ _ hr ht with h|h
      · exact ⟨t,ht,h _ hra,htb⟩
      · exact ⟨r,hr,hra,h _ htb⟩
    obtain ⟨p,hp,hpa,hpb⟩ := ex
    obtain ⟨d,hd,da,db⟩ := (one _ hp).1.2.2.2.2 _ _ hpa hpb
    exact ⟨d,le_union hj hp _ hd,da,db⟩

/-- Adjoin any positive subset and close under filter operations. -/
theorem adjoin_positive (h : Models s) (pf : Proper s I f) (ha : Sub s A I)
    (pos : Positive s f A) :
    ∃ g, Proper s I g ∧ Sub s f g ∧ s.mem A g := by
  obtain ⟨P,hP⟩ := h.power I
  obtain ⟨g,hg⟩ : ∃ g, ∀ B, s.mem B g ↔ s.mem B P ∧
      ∃ C, s.mem C f ∧ ∀ x, s.mem x C → s.mem x A → s.mem x B := by separate_fo h
  have hw (B : M) : s.mem B g ↔ With s I f A B :=
    (hg B).trans (and_congr (hP B) Iff.rfl)
  have sub : Sub s f g :=
    fun B hb => (hw B).mpr ⟨pf.2.1 B hb,B,hb,fun _ hx _ => hx⟩
  refine ⟨g,⟨sub _ pf.1,fun B hb => ((hw B).mp hb).1,?_,?_,?_⟩,sub,?_⟩
  · intro B hb
    obtain ⟨_,C,hc,w⟩ := (hw _).mp hb
    obtain ⟨x,hx,hx'⟩ := pos C hc
    exact ⟨x,w x hx hx'⟩
  · intro B D hb bd di
    obtain ⟨_,C,hc,w⟩ := (hw _).mp hb
    exact (hw D).mpr ⟨di,C,hc,fun x hx hx' => bd x (w x hx hx')⟩
  · intro B D hb hd
    obtain ⟨bi,C,hc,w⟩ := (hw _).mp hb
    obtain ⟨_,E,he,t⟩ := (hw _).mp hd
    obtain ⟨J,hj,jc,je⟩ := pf.2.2.2.2 C E hc he
    obtain ⟨L,hl⟩ := intersection h B D
    have lb : Sub s L B := fun _ hx => ((hl _).mp hx).1
    exact ⟨L,(hw L).mpr ⟨trans lb bi,J,hj,fun x hx ha' =>
      (hl x).mpr ⟨w x (jc _ hx) ha',t x (je _ hx) ha'⟩⟩,lb,fun _ hx => ((hl _).mp hx).2⟩
  · exact (hw A).mpr ⟨ha,I,pf.1,fun _ _ hx => hx⟩

theorem extend (h : Models s) : Extension s := by
  intro I f pf
  obtain ⟨P,hP⟩ := h.power I
  obtain ⟨Q,hQ⟩ := h.power P
  obtain ⟨K,hK⟩ : ∃ K, ∀ g, s.mem g K ↔ s.mem g Q ∧
      (Proper s I g ∧ Sub s f g) := by separate_fo h
  have hk (g) : s.mem g K ↔ Proper s I g ∧ Sub s f g :=
    (hK g).trans ⟨And.right,fun r => ⟨(hQ _).mpr (fun _ hx => (hP _).mpr (r.1.2.1 _ hx)),r⟩⟩
  have bottom : Bottom s K f := ⟨(hk _).mpr ⟨pf,sub_refl _ _⟩,fun g hg => ((hk _).mp hg).2⟩
  obtain ⟨u,hu,hmax⟩ := maximalMember h (closed_extensions hk) bottom
  obtain ⟨pu,fu⟩ := (hk u).mp hu
  refine ⟨u,⟨pu,fun A ha => ?_⟩,fu⟩
  by_cases pos : Positive s u A
  · obtain ⟨g,pg,ug,ag⟩ := adjoin_positive h pu ha pos
    exact .inl (hmax g ((hk _).mpr ⟨pg,trans fu ug⟩) ug A ag)
  · obtain ⟨D,hd⟩ : ∃ D, ∀ x, s.mem x D ↔ s.mem x I ∧ ¬ s.mem x A := by separate_fo h
    have ex : ∃ B, s.mem B u ∧ ¬ ∃ x, s.mem x B ∧ s.mem x A := by
      by_contra hn
      exact pos (fun B hb => Classical.byContradiction fun he => hn ⟨B,hb,he⟩)
    obtain ⟨B,hb,he⟩ := ex
    have bd : Sub s B D := fun x hx =>
      (hd x).mpr ⟨pu.2.1 B hb _ hx,fun hx' => he ⟨x,hx,hx'⟩⟩
    exact .inr ⟨D,pu.2.2.2.1 _ _ hb bd (fun _ hx => ((hd _).mp hx).1),hd⟩

end ZF.Ultra
