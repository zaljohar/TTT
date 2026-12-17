import ZF.LeastCore
import ZF.TheoryClosure
import ZF.Statements
import ZF.Proof

/-!
ZFC proves that the closed-set sentence is equivalent to absence of
a finite certificate of refutation. The certificate is a tree of facts.
The quantification over sets in Guard tests the Horn closure restricted
to the finitely many conclusions found as subtrees of that tree.
-/
namespace ZF.Code.Finite
variable {M : Type} {s : Str M} {H : M}

def Domain (s : Str M) (H : M) : Prop :=
  s.mem (o s) H ∧ (∀ x y, s.mem (c s x y) H ↔ s.mem x H ∧ s.mem y H) ∧
    (∀ B, s.mem (o s) B → (∀ x y, s.mem x B → s.mem y B → s.mem (c s x y) B) →
      ∀ x, s.mem x H → s.mem x B)

theorem domain_exists (h : Models s) : ∃ H, Domain s H := by
  obtain ⟨H,hz,hp,hd,hm⟩ := h.pairClosure
  exact ⟨H,hz,fun x y => ⟨hd x y,fun ⟨a,b⟩ => hp _ _ a b⟩,hm⟩

theorem reach_min {t b : M} (ht : Reach s H t) (hb : Closed s (store s b)) :
    s.mem t b := by
  obtain ⟨u,_,hu⟩ := ht
  apply hu b
  let P := fun a => s.mem a b
  exact step_mono (s := s) (P := P) (Q := P) (R := P)
    (S := fun a => Below s a u → s.mem a b) (fun _ e => e) (fun _ e _ => e) hb

/-- A least internally represented set closed under all 55 clauses. The
    last equivalence characterizes its elements by finite witnesses. -/
theorem least (h : Models s) (a : Domain s H) :
    ∃ b, Closed s (store s b) ∧ (∀ z, Closed s (store s z) →
      ∀ t, s.mem t b → s.mem t z) ∧ (∀ t, s.mem t b ↔ s.mem t H ∧ Reach s H t) := by
  obtain ⟨b,hb⟩ := exists_reach h H
  exact ⟨b,reach_closed a.1 a.2.1 hb,
    fun _ hz _ ht => reach_min ((hb _).mp ht).2 hz, hb⟩

def bad (s : Str M) : M := c s (nine s) (c s (o s) (o s))

theorem bad_in_domain (a : Domain s H) : s.mem (bad s) H := by
  simp only [bad,nine,eight,seven,six,five,four,three,two,one,su,a.2.1,a.1,and_self]

theorem con_iff (h : Models s) (a : Domain s H) : ConNF s ↔ ¬ Reach s H (bad s) := by
  constructor
  · rintro ⟨b,bc,nb⟩ r
    exact nb (reach_min r bc)
  · intro n
    obtain ⟨b,bc,_,hb⟩ := least h a
    exact ⟨b,bc,fun hm => n ((hb _).mp hm).2⟩

def NoTrace (s : Str M) : Prop :=
  ¬ ∃ H, Domain s H ∧ Reach s H (bad s)

theorem trace_iff (h : Models s) : ConNF s ↔ NoTrace s := by
  constructor
  · rintro hc ⟨H,a,r⟩
    exact (con_iff h a).mp hc r
  · intro n
    obtain ⟨A,ha⟩ := domain_exists h
    exact (con_iff h ha).mpr fun r => n ⟨A,ha,r⟩

def HasLeast (s : Str M) : Prop :=
  ∃ H b, Domain s H ∧ Closed s (store s b) ∧ (∀ z, Closed s (store s z) →
    ∀ t, s.mem t b → s.mem t z) ∧ (∀ t, s.mem t b ↔ s.mem t H ∧ Reach s H t)

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def traceSentence : Sentence NoTrace := by reify_fo
def leastSentence : Sentence HasLeast := by reify_fo
theorem trace_closed : traceSentence.form.Closed := by check_fo_closed
theorem least_closed : leastSentence.form.Closed := by check_fo_closed

theorem ZFC_has_least : Proves ZFC leastSentence.form := by
  apply complete
  intro M _ s h v
  apply (leastSentence.correct s v).mpr
  obtain ⟨H,hh⟩ := domain_exists h
  obtain ⟨b,bc,bm,be⟩ := least h hh
  exact ⟨H,b,hh,bc,bm,be⟩

theorem ZFC_trace_iff : Proves ZFC (SetAx.bic conSentence.form traceSentence.form) := by
  apply complete
  intro M _ s h v
  apply SetAx.evBic _ _ |>.mpr
  rw [conSentence.correct,traceSentence.correct]
  exact trace_iff h
end ZF.Code.Finite
