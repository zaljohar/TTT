import ZF.BethCalibration
import ZF.EndToEnd

/-! Interpretation of the actual purified output in transitive structures
full for subsets. This independent calibration imports the proof, and is
never imported by the proof. -/
noncomputable section
namespace ZF.BethCalibration
open ZFSet Cardinal Ordinal Code
variable {M : Type} {s : Str M} {e : M → ZFSet.{0}}

/-- Ordinary hereditary cardinality, using TC({x}). -/
def Hbelow (k : Cardinal.{0}) := {x : ZFSet.{0} | (BethCardinal.hull x).card < k}

namespace Realizes
variable (r : Realizes s e)
include r

theorem extensional {x y : M} (same : ∀ z, s.mem z x ↔ s.mem z y) : x = y := by
  apply r.inj
  apply ZFSet.ext
  intro t
  constructor
  · intro hx
    obtain ⟨z,rfl⟩ := r.down hx
    exact r.mem.mp ((same z).mp (r.mem.mpr hx))
  · intro hy
    obtain ⟨z,rfl⟩ := r.down hy
    exact r.mem.mp ((same z).mpr (r.mem.mpr hy))

theorem unordered (x a b : M) :
    SetAx.Unordered s x a b ↔ e x = ({e a, e b} : ZFSet.{0}) := by
  constructor
  · intro hu
    apply ZFSet.ext
    intro t
    rw [mem_pair]
    constructor
    · intro ht
      obtain ⟨z,rfl⟩ := r.down ht
      exact ((hu z).mp (r.mem.mpr ht)).imp (congrArg e) (congrArg e)
    · rintro (rfl|rfl)
      · exact r.mem.mp ((hu _).mpr (.inl rfl))
      · exact r.mem.mp ((hu _).mpr (.inr rfl))
  · intro eq z
    rw [r.mem,eq,mem_pair,r.inj.eq_iff,r.inj.eq_iff]

theorem defined : Erase.Defined s := by
  have empty (x) : ¬ s.mem x s.zero := by rw [r.mem,r.zero]; simp
  have pair (a b) : SetAx.Kuratowski s (s.pair a b) a b := by
    intro x
    rw [r.mem,r.pair,ZFSet.pair,mem_pair,r.unordered,r.unordered]
    simp
  constructor
  · intro x
    exact ⟨fun eq => eq.symm ▸ empty,fun ex => r.extensional (fun z => iff_of_false (ex z) (empty z))⟩
  · intro x a b
    exact ⟨fun eq => eq.symm ▸ pair a b,
      fun p => r.extensional (fun z => (p z).trans (pair a b z).symm)⟩

/-- The complete model tuple of the exact pure sentence has strict
hereditary size below the named beth. -/
theorem read_model {v : Nat → M} (ev : Beth.BoundedExistence.eval s v) :
    ∃ H b u R a t l, e (Beth.modelTuple s H b u R a t l) ∈ Hbelow (beth (ω * 4)) ∧
      Syntax s (store s b) H ∧ Assignments s (store s b) (tables s u R a t l) ∧
      Truth s (store s b) (tables s u R a t l) ∧
      NFconditions (store s b) (tables s u R a t l) := by
  have data := (Beth.hereditarySentence.correct s v).mp
    ((eval_purify r.defined v Beth.hereditarySentence.form).mp ev)
  obtain ⟨_,_,_,_,_,H,b,u,four,R,a,t,l,sm,rest⟩ := data
  exact ⟨H,b,u,R,a,t,l,r.reads_hereditary four sm,rest⟩

theorem read_construction {v : Nat → M} (ev : Beth.Construction.eval s v) :
    ∃ N B C D L H b f W E Q, Beth.Four s N B C D L ∧
      e L = BethCardinal.blocks 4 ∧ (e L).card = beth (ω * 4) ∧
      (∀ x, s.mem x L → e x ∈ Hbelow (beth (ω * 4))) ∧
      Beth.SmallAssembly s L N H b f W E ∧ Beth.BoundedModel s L H b Q ∧
      Beth.SmallDatabase s L H := by
  have data := (Beth.constructionSentence.correct s v).mp
    ((eval_purify r.defined v Beth.constructionSentence.form).mp ev)
  obtain ⟨N,B,C,D,L,H,b,f,W,E,Q,four,bound,sm,_,model,db⟩ := data
  obtain ⟨eq,card,size⟩ := r.calibration four
  exact ⟨N,B,C,D,L,H,b,f,W,E,Q,four,eq,card,fun x hx => size x (bound x hx).1,sm,model,db⟩

end Realizes
end ZF.BethCalibration
