import ZF.RamseyUltra
import ZF.QuotientBase

/-! Transfer the selection filter to truth values modulo the ultrafilter.
The relation R records the test pairs related by shifting all indices. -/
namespace ZF.Ramsey
open Stage Ultra Product
variable {M : Type} (s : Str M)

def Relabel (N T P R : M) :=
  ∀ p q, s.mem p T → Graph s R p q →
    ∀ f g, Tuple s N N f → Tuple s N N g → Follows s N f g →
      (Graph s P f q ↔ Graph s P g p)

def Invariant (T P R U : M) :=
  ∀ p q, s.mem p T → Graph s R p q →
    (Large s U (fun f => Graph s P f p) ↔ Large s U (fun f => Graph s P f q))

def ModuloShift := ∀ N T P, Omega s N → Bounded s N T P →
  ∃ I U, Ambiguous s N T P I U ∧ ∀ R, Relabel s N T P R → Invariant s T P R U

variable {s} {N T P R I U : M}

theorem invariant (h : Models s) (amb : Ambiguous s N T P I U)
    (rel : Relabel s N T P R) : Invariant s T P R U := by
  intro p q hp pq
  obtain ⟨F,hF⟩ := h.adjoin s.zero p
  have ft : TreeRec.Sub s F T := by
    intro z hz
    rcases (hF _).mp hz with e|e
    · exact (h.empty z e).elim
    · exact e.symm ▸ hp
  obtain ⟨A,ha,ea⟩ := amb.2.2 _ (Finite.adjoin (finite_empty s) hF) ft
  have same : Large s U (fun f => Graph s P f p ↔ Graph s P f q) := by
    refine ⟨A,ha,fun f hf => ?_⟩
    obtain ⟨fi,g,tg,fg,eq⟩ := (ea _).mp hf
    exact (eq p ((hF _).mpr (.inr rfl))).trans
      (rel p q hp pq f g ((amb.1 f).mp fi) tg fg).symm
  exact ⟨fun e => Large.combine amb.2.1.1 same e (fun _ _ ih => ih.mp),
    fun e => Large.combine amb.2.1.1 same e (fun _ _ ih => ih.mpr)⟩

theorem modulo_shift (h : Models s) : ModuloShift s := by
  intro N T P onat bd
  obtain ⟨I,U,amb⟩ := all_tests h N T P onat bd
  exact ⟨I,U,amb,fun _ => invariant h amb⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def moduloSentence : Sentence ModuloShift := by reify_fo
theorem modulo_closed : moduloSentence.form.Closed := by check_fo_closed
def Modulo := purify moduloSentence.form
theorem modulo_pure_closed : PureForm Modulo ∧ Modulo.Closed :=
  ⟨purify_pure _,purify_closed modulo_closed⟩

theorem pure_modulo : Proves PureZFC Modulo := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ r h v
  exact (moduloSentence.correct r v).mpr (modulo_shift h)

end ZF.Ramsey
