import ZF.Ultra

/-!
Sections 5.2 and 6.2. The representatives form an arbitrary internal
family of functions on I. One can use a full function space or a
restricted family of cylinder functions; closure under existential
witnesses is a separate condition and is not used in the atomic cases.
-/
namespace ZF.Product
open Stage Ultra TreeRec
variable {M : Type} (s : Str M)

def FunctionOn (I f : M) :=
  (∀ i, s.mem i I → ∃ x, Graph s f i x) ∧
  (∀ i x y, s.mem i I → Graph s f i x → Graph s f i y → x = y)

def Family (I F : M) := ∀ f, s.mem f F → FunctionOn s I f

/-- Large means that the property holds throughout a member of the filter.
    When the event is a definable set, large_iff below identifies this with
    membership of that very event in the filter. -/
def Large (U : M) (P : M → Prop) := ∃ A, s.mem A U ∧ ∀ i, s.mem i A → P i

def SameAt (f g i : M) := ∃ x, Graph s f i x ∧ Graph s g i x
def EqualMod (U f g : M) := Large s U (SameAt s f g)
def HoldsAt (R f g i : M) := ∃ x y, Graph s f i x ∧ Graph s g i y ∧
  s.mem (s.pair i (s.pair x y)) R
def HoldsMod (U R f g : M) := Large s U (HoldsAt s R f g)

def ClassOf (U F f A : M) := ∀ g, s.mem g A ↔ s.mem g F ∧ EqualMod s U f g
def Classes (U F Q : M) := ∀ A, s.mem A Q ↔ ∃ f, s.mem f F ∧ ClassOf s U F f A

variable {s} {I U F Q f g k l R A B : M}

theorem large_iff (pf : Proper s I U) {P : M → Prop} (ha : ∀ i, s.mem i A ↔ s.mem i I ∧ P i) :
    Large s U P ↔ s.mem A U := by
  constructor
  · rintro ⟨D,hd,e⟩
    exact pf.2.2.2.1 D A hd
      (fun i hi => (ha i).mpr ⟨pf.2.1 _ hd i hi,e i hi⟩)
      (fun i hi => ((ha i).mp hi).1)
  · exact fun a => ⟨A,a,fun i hi => ((ha i).mp hi).2⟩

theorem Large.combine (pf : Proper s I U) {P D T : M → Prop}
    (hp : Large s U P) (hd : Large s U D)
    (imp : ∀ i, s.mem i I → P i → D i → T i) : Large s U T := by
  obtain ⟨A,ha,hpa⟩ := hp
  obtain ⟨B,hb,hdb⟩ := hd
  obtain ⟨C,hc,l,r⟩ := pf.2.2.2.2 _ _ ha hb
  exact ⟨C,hc,fun i hi => imp i (pf.2.1 _ hc _ hi) (hpa i (l _ hi)) (hdb i (r _ hi))⟩

theorem eq_refl (pf : Proper s I U) (hf : FunctionOn s I f) : EqualMod s U f f := by
  refine ⟨I,pf.1,?_⟩
  intro i hi
  obtain ⟨x,hx⟩ := hf.1 _ hi
  exact ⟨x,hx,hx⟩

theorem EqualMod.symm (e : EqualMod s U f g) : EqualMod s U g f := by
  obtain ⟨A,a,t⟩ := e
  refine ⟨A,a,?_⟩
  intro i hi
  obtain ⟨x,x₁,x₂⟩ := t i hi
  exact ⟨x,x₂,x₁⟩

theorem eq_trans (pf : Proper s I U) (hg : FunctionOn s I g)
    (a : EqualMod s U f g) (b : EqualMod s U g k) : EqualMod s U f k := by
  apply Large.combine pf a b
  rintro i hi ⟨x,fx,gx⟩ ⟨y,gy,ky⟩
  obtain rfl := hg.2 i x y hi gx gy
  exact ⟨x,fx,ky⟩

theorem rel_congr_one (pf : Proper s I U) (hf : FunctionOn s I f) (hg : FunctionOn s I g)
    (a : EqualMod s U f k) (b : EqualMod s U g l)
    (e : HoldsMod s U R f g) : HoldsMod s U R k l := by
  have ab : Large s U (fun i => SameAt s f k i ∧ SameAt s g l i) :=
    Large.combine pf a b (fun _ _ u v => ⟨u,v⟩)
  apply Large.combine pf ab e
  rintro i hi ⟨⟨x,fx,kx⟩,⟨y,gy,ly⟩⟩ ⟨p,q,fp,gq,t⟩
  obtain rfl := hf.2 i x p hi fx fp
  obtain rfl := hg.2 i y q hi gy gq
  exact ⟨x,y,kx,ly,t⟩

theorem rel_congr (pf : Proper s I U) (hf : FunctionOn s I f) (hg : FunctionOn s I g)
    (hk : FunctionOn s I k) (hl : FunctionOn s I l)
    (a : EqualMod s U f k) (b : EqualMod s U g l) :
    HoldsMod s U R f g ↔ HoldsMod s U R k l :=
  ⟨rel_congr_one pf hf hg a b,rel_congr_one pf hk hl a.symm b.symm⟩

theorem make_class (h : Models s) (U F f : M) : ∃ A, ClassOf s U F f A := by
  unfold ClassOf
  separate_fo h

theorem classes (h : Models s) (U F : M) : ∃ Q, Classes s U F Q := by
  unfold Classes
  replace_fo h
  intro f _
  obtain ⟨A,ha⟩ := make_class h U F f
  exact ⟨A,ha,fun B hb => h.ext fun x => (hb x).trans (ha x).symm⟩

theorem class_eq (h : Models s) (pf : Proper s I U)
    (hf : s.mem f F) (hf' : FunctionOn s I f) (hg' : FunctionOn s I g)
    (ha : ClassOf s U F f A) (hb : ClassOf s U F g B) :
    A = B ↔ EqualMod s U f g := by
  constructor
  · rintro rfl
    have hA := (ha f).mpr ⟨hf,eq_refl pf hf'⟩
    exact ((hb _).mp hA).2.symm
  · intro e
    apply h.ext
    intro k
    exact (ha _).trans ((and_congr Iff.rfl
      ⟨eq_trans pf hf' e.symm,eq_trans pf hg' e⟩).trans (hb _).symm)

theorem rep (h : Models s) (pf : Proper s I U) (family : Family s I F)
    (hq : Classes s U F Q) (a : s.mem A Q) (fa : s.mem f A) :
    s.mem f F ∧ ClassOf s U F f A := by
  obtain ⟨g,hg,ha⟩ := (hq _).mp a
  obtain ⟨hf,e⟩ := (ha _).mp fa
  obtain ⟨B,hb⟩ := make_class h U F f
  have ab := (class_eq h pf hg (family _ hg) (family _ hf) ha hb).mpr e
  exact ⟨hf,ab.symm ▸ hb⟩

end ZF.Product
