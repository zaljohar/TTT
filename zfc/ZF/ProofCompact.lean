import ZF.ProofRules
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Finset.Basic

/-! A consistent root has a simultaneous propositional assignment. This is
metatheory of the finite calculus. No filter occurs in a derivation. -/

namespace ZF.Henkin

open Filter

variable {T : Form → Prop} {p : Form}

/-- A finite open extension deciding every specified atom.
Only the listed atoms need be decided. -/
private theorem decide_all (l : List Atom) (Γ : List Lit) (h : ¬ Closed T p Γ) :
    ∃ Δ, ¬ Closed T p Δ ∧ (∀ a ∈ Γ, a ∈ Δ) ∧
      ∀ a ∈ l, ∃ b : Bool, (a,b) ∈ Δ := by
  induction l generalizing Γ with
  | nil => exact ⟨Γ,h,fun _ ha => ha, by simp⟩
  | cons a l ih =>
    have step : ∃ b : Bool, ¬ Closed T p ((a,b) :: Γ) := by
      by_contra hn
      exact h (.fork a (by_contra fun hp => hn ⟨true,hp⟩)
        (by_contra fun hp => hn ⟨false,hp⟩))
    obtain ⟨b,hb⟩ := step
    obtain ⟨Δ,hd,he,hf⟩ := ih _ hb
    refine ⟨Δ,hd,fun x hx => he x (List.mem_cons_of_mem _ hx),?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hl
    · exact ⟨b, he _ List.mem_cons_self⟩
    · exact hf x hl

private theorem local_assignment (h : ¬ Proves T p) (d : Finset Atom) :
    ∃ b : Atom → Prop, ∀ c, Rule T p c → (∀ l ∈ c, l.1 ∈ d) → ok b c := by
  classical
  obtain ⟨Δ,hd,_,hf⟩ := decide_all d.toList [] h
  let b := fun a : Atom => (a,true) ∈ Δ
  refine ⟨b,fun c hc hs => ?_⟩
  by_contra hn
  apply hd
  refine .leaf hc ?_
  intro l hl
  have hfalse : ¬ yes b l := fun hy => hn ((ok_iff _ _).mpr ⟨l,hl,hy⟩)
  have he : ∃ s, (l.1,s) ∈ Δ := hf _ (Finset.mem_toList.mpr (hs l hl))
  rcases l with ⟨a,_|_⟩
  · exact not_not.mp hfalse
  · obtain ⟨_|_,hmem⟩ := he
    · exact hmem
    · exact (hfalse hmem).elim

private theorem ok_limit (U : Ultrafilter (Finset Atom)) (b : Finset Atom → Atom → Prop)
    (c : Clause) :
    ok (fun a => ∀ᶠ d in U, b d a) c ↔ ∀ᶠ d in U, ok (b d) c := by
  induction c with
  | nil => simp only [ok,eventually_const]
  | cons l c ih =>
    rcases l with ⟨a,_|_⟩ <;>
      simp only [ok,yes,Bool.false_eq_true, ↓reduceIte,ih,Ultrafilter.eventually_or,
        Ultrafilter.eventually_not]

theorem assignment (h : ¬ Proves T p) :
    ∃ b : Atom → Prop, ∀ c, Rule T p c → ok b c := by
  classical
  choose b hb using local_assignment h
  let U : Ultrafilter (Finset Atom) := Ultrafilter.of atTop
  have hU : U.toFilter ≤ atTop := Ultrafilter.of_le _
  refine ⟨fun a => ∀ᶠ d in U, b d a, fun c hc => (ok_limit U b c).mpr ?_⟩
  refine ((eventually_ge_atTop (c.map Prod.fst).toFinset).filter_mono hU).mono ?_
  intro d hd
  apply hb d c hc
  exact fun _ hl => hd (List.mem_toFinset.mpr (List.mem_map_of_mem hl))

end ZF.Henkin
