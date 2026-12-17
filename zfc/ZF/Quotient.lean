import ZF.QuotientBase

/-!
The quotient is formed once for all the predicates. Its projection graph
and each induced relation are actual sets of ordered pairs. The final
theorem also collects the answers for any set of indexed predicates.
-/
namespace ZF.Product
open Stage Ultra TreeRec
variable {M : Type} (s : Str M)

def Projection (F Q p : M) := ∀ t, s.mem t p ↔
  ∃ f A, t = s.pair f A ∧ s.mem A Q ∧ s.mem f F ∧ s.mem f A

def Induced (U Q R E : M) := ∀ t, s.mem t E ↔
  ∃ A B, t = s.pair A B ∧ s.mem A Q ∧ s.mem B Q ∧
    ∃ f g, s.mem f A ∧ s.mem g B ∧ HoldsMod s U R f g

def EqualsEvent (I U f g : M) :=
  ∃ D, s.mem D U ∧ ∀ i, s.mem i D ↔ s.mem i I ∧ SameAt s f g i

def BinaryEvent (I U R f g : M) :=
  ∃ D, s.mem D U ∧ ∀ i, s.mem i D ↔ s.mem i I ∧ HoldsAt s R f g i

def Reads (I U Q p R E : M) :=
  Induced s U Q R E ∧
  (∀ f g A B, Graph s p f A → Graph s p g B →
    (Graph s E A B ↔ BinaryEvent s I U R f g))

def Atomic (I U F Q p : M) :=
  Classes s U F Q ∧ Projection s F Q p ∧
  (∀ f, s.mem f F → ∃ A, Graph s p f A ∧ ∀ B, Graph s p f B → B = A) ∧
  (∀ A, s.mem A Q → ∃ f, Graph s p f A) ∧
  (∀ f g A B, Graph s p f A → Graph s p g B → (A = B ↔ EqualsEvent s I U f g)) ∧
  (∀ R, ∃ E, Reads s I U Q p R E) ∧
  (∀ L, ∃ P, ∀ t, s.mem t P ↔ ∃ R, s.mem R L ∧
    ∃ E, t = s.pair R E ∧ Reads s I U Q p R E)

def AtomicTransfer := ∀ I U F, IsUltra s I U → Family s I F →
  ∃ Q p, Atomic s I U F Q p

variable {s} {I U F Q p f g R E A B : M}

theorem projection (h : Models s) (F Q : M) :
    ∃ p, Projection s F Q p := by
  obtain ⟨P,hP⟩ := pairBox h F Q
  obtain ⟨p,hp⟩ : ∃ p, ∀ t, s.mem t p ↔ s.mem t P ∧
      ∃ f A, t = s.pair f A ∧ s.mem A Q ∧ s.mem f F ∧ s.mem f A := by separate_fo h
  refine ⟨p,fun t => (hp t).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨f,A,rfl,ha,hf,_⟩ := e
  exact hP _ _ hf ha

theorem induced (h : Models s) (U Q R : M) :
    ∃ E, Induced s U Q R E := by
  obtain ⟨P,hP⟩ := pairBox h Q Q
  obtain ⟨E,he⟩ : ∃ E, ∀ t, s.mem t E ↔ s.mem t P ∧
      ∃ A B, t = s.pair A B ∧ s.mem A Q ∧ s.mem B Q ∧
        ∃ f g, s.mem f A ∧ s.mem g B ∧ HoldsMod s U R f g := by separate_fo h
  refine ⟨E,fun t => (he t).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨A,B,rfl,ha,hb,_⟩ := e
  exact hP _ _ ha hb

theorem Projection.atPair (hp : Projection s F Q p) (h : Models s) (f A : M) :
    Graph s p f A ↔ s.mem A Q ∧ s.mem f F ∧ s.mem f A := by
  rw [Graph,hp]
  constructor
  · rintro ⟨u,v,e,k⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact k
  · exact fun k => ⟨f,A,rfl,k⟩

theorem eq_event (h : Models s) (pf : Proper s I U) :
    EqualMod s U f g ↔ EqualsEvent s I U f g := by
  constructor
  · intro he
    obtain ⟨D,hd⟩ : ∃ D, ∀ i, s.mem i D ↔ s.mem i I ∧ SameAt s f g i := by separate_fo h
    exact ⟨D,(large_iff pf hd).mp he,hd⟩
  · rintro ⟨D,d,hd⟩
    exact (large_iff pf hd).mpr d

theorem bin_event (h : Models s) (pf : Proper s I U) :
    HoldsMod s U R f g ↔ BinaryEvent s I U R f g := by
  constructor
  · intro he
    obtain ⟨D,hd⟩ : ∃ D, ∀ i, s.mem i D ↔ s.mem i I ∧ HoldsAt s R f g i := by separate_fo h
    exact ⟨D,(large_iff pf hd).mp he,hd⟩
  · rintro ⟨D,d,hd⟩
    exact (large_iff pf hd).mpr d

theorem match_eq (h : Models s) (pf : Proper s I U) (family : Family s I F)
    (hq : Classes s U F Q) (hp : Projection s F Q p)
    (fa : Graph s p f A) (gb : Graph s p g B) : A = B ↔ EqualMod s U f g := by
  obtain ⟨ha,hf,af⟩ := (hp.atPair h f A).mp fa
  obtain ⟨hb,hg,bg⟩ := (hp.atPair h g B).mp gb
  exact class_eq h pf hf (family _ hf) (family _ hg)
    (rep h pf family hq ha af).2 (rep h pf family hq hb bg).2

theorem reads (h : Models s) (pf : Proper s I U) (family : Family s I F)
    (hq : Classes s U F Q) (hp : Projection s F Q p)
    (he : Induced s U Q R E) : Reads s I U Q p R E := by
  refine ⟨he,?_⟩
  intro a b X Y ax by'
  obtain ⟨hx,ha,xa⟩ := (hp.atPair h a X).mp ax
  obtain ⟨hy,hb,yb⟩ := (hp.atPair h b Y).mp by'
  rw [Graph,he,← bin_event h pf]
  constructor
  · rintro ⟨V,W,e,_,_,k,l,xk,yl,t⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    have aX := (rep h pf family hq hx xa).2
    have bY := (rep h pf family hq hy yb).2
    obtain ⟨hk,ak⟩ := (aX k).mp xk
    obtain ⟨hl,bl⟩ := (bY l).mp yl
    exact (rel_congr pf (family _ ha) (family _ hb) (family _ hk) (family _ hl) ak bl).mpr t
  · exact fun t => ⟨X,Y,rfl,hx,hy,a,b,xa,yb,t⟩

theorem atomic_of_proper (h : Models s) (pf : Proper s I U) (family : Family s I F) :
    ∃ Q p, Atomic s I U F Q p := by
  obtain ⟨Q,hq⟩ := classes h U F
  obtain ⟨p,hp⟩ := projection h F Q
  have hr (R : M) : ∃ E, Reads s I U Q p R E := by
    obtain ⟨E,he⟩ := induced h U Q R
    exact ⟨E,reads h pf family hq hp he⟩
  have proj {a X} (ha : s.mem a F) (ax : ClassOf s U F a X) : Graph s p a X :=
    (hp.atPair h a X).mpr ⟨(hq _).mpr ⟨a,ha,ax⟩,ha,
      (ax _).mpr ⟨ha,eq_refl pf (family _ ha)⟩⟩
  refine ⟨Q,p,hq,hp,?_,?_,?_,hr,?_⟩
  · intro a ha
    obtain ⟨X,ax⟩ := make_class h U F a
    exact ⟨X,proj ha ax,fun _ e => (match_eq h pf family hq hp e (proj ha ax)).mpr
      (eq_refl pf (family _ ha))⟩
  · intro X hX
    obtain ⟨a,ha,ax⟩ := (hq X).mp hX
    exact ⟨a,proj ha ax⟩
  · intro a b X Y ax by'
    exact (match_eq h pf family hq hp ax by').trans (eq_event h pf)
  · intro L
    replace_fo h
    intro R _
    obtain ⟨E,hE⟩ := hr R
    refine ⟨s.pair R E,⟨E,rfl,hE⟩,?_⟩
    rintro t ⟨E',rfl,hE'⟩
    exact congrArg (s.pair R) (h.ext fun z => (hE'.1 z).trans (hE.1 z).symm)

theorem atomic_transfer (h : Models s) : AtomicTransfer s :=
  fun _ _ _ hu family => atomic_of_proper h hu.1 family

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
def quotientSentence : Sentence AtomicTransfer := by reify_fo
theorem quotient_closed : quotientSentence.form.Closed := by check_fo_closed
def QuotientTransfer := purify quotientSentence.form
theorem quotient_pure_closed : PureForm QuotientTransfer ∧ QuotientTransfer.Closed :=
  ⟨purify_pure _,purify_closed quotient_closed⟩

theorem pure_quotient : Proves PureZFC QuotientTransfer := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ r h v
  exact (quotientSentence.correct r v).mpr (atomic_transfer h)

end ZF.Product
