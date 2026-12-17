import ZF.GraphVertex
import ZF.TowerGraph

/-!
# Balls of vertex tails

The operation 'Widen' moves each cutoff down by one with truncation at zero.
A position belongs to the next ball exactly when the position one level
above it belongs to the preceding ball. This avoids external subtraction.
-/
namespace ZF.Ray
open Stage
variable {M : Type} (s : Str M)

def Widen (W _n U V : M) := ∀ x, s.mem x V ↔ s.mem x W ∧
  ∃ i k l y, Position s x i k ∧ Succ s k l ∧ Position s y i l ∧ s.mem y U

def Balls (W X H : M) := Iterates s X (Widen s W) H

def Tail (W U : M) :=
  Tower.Sub s U W ∧ ∀ x y i k l, s.mem x U → s.mem y W →
    Position s x i k → Position s y i l → (k = l ∨ Succ s k l) → s.mem y U

def Holds (G B x F : M) :=
  ∀ g, s.mem g G → Fixes s g F → Tower.act s B g x x

def Local (G W U Y B : M) :=
  ∀ x, s.mem x Y → ∃ F, Tower.Fin s W F ∧ Tower.Sub s F U ∧ Holds s G B x F

def Trim (G W U Y B : M) :=
  ∀ x F, s.mem x Y → Tower.Fin s W F → Holds s G B x F →
    ∀ g, s.mem g G → (∀ w, s.mem w F → s.mem w U → Graph s g w w) → Tower.act s B g x x

variable {s} {N L C D J W E G A X H U V F T n m i k l x y : M}

theorem finSub (h : Models s) (hf : Tower.Fin s W F) (sub : Tower.Sub s T F) :
    Tower.Fin s W T := by
  refine ⟨fun x hx => hf.1 x (sub _ hx),?_⟩
  intro I z ins
  obtain ⟨P,hP⟩ := h.power W
  obtain ⟨R,hR⟩ : ∃ R, ∀ a, s.mem a R ↔ s.mem a P ∧
      ∀ b, Tower.Sub s b a → s.mem b I := by separate_fo h
  suffices s.mem F R from ((hR _).mp this).2 T sub
  apply hf.2 R
  · refine (hR _).mpr ⟨(hP _).mpr (Tower.fin0 h W).1,?_⟩
    intro b sb
    have e : b = s.zero := h.ext fun x => ⟨sb x,fun hx => (h.empty x hx).elim⟩
    exact e.symm ▸ z
  · intro a x p ha hx hp
    obtain ⟨aw,ih⟩ := (hR _).mp ha
    refine (hR _).mpr ⟨(hP _).mpr ?_,?_⟩
    · intro t ht
      rcases (hp _).mp ht with e|rfl
      · exact (hP _).mp aw t e
      · exact hx
    · intro b sb
      obtain ⟨c,hc⟩ : ∃ c, ∀ t, s.mem t c ↔ s.mem t b ∧ s.mem t a := by separate_fo h
      by_cases xb : s.mem x b
      · apply ins c x b (ih c (fun _ ht => ((hc _).mp ht).2)) hx
        intro t
        rw [hc]
        refine ⟨fun ht => ((hp t).mp (sb t ht)).imp_left (fun e => ⟨ht,e⟩),?_⟩
        rintro (⟨ht,_⟩|rfl)
        · exact ht
        · exact xb
      · exact ih b fun t ht => ((hp t).mp (sb _ ht)).resolve_right (fun e => xb (e ▸ ht))

def widenQ : Relation 4 (fun {_} r v => Widen r (v 3) (v 0) (v 1) (v 2)) := by reify_fo

theorem balls (h : Models s) (W X : M) : ∃ H, Balls s W X H := by
  apply iterate h X widenQ (fun _ => W)
  intro n _ U
  obtain ⟨V,hV⟩ : ∃ V, Widen s W n U V := by unfold Widen; separate_fo h
  exact ⟨V,hV,fun _ hu => h.ext fun x => (hu x).trans (hV x).symm⟩

theorem Position.unique (a : Position s x i k) (h : Models s) {j : M}
    (b : Position s x j l) : i = j ∧ k = l := by
  obtain ⟨c,hc,ca⟩ := a
  obtain ⟨d,hd,da⟩ := b
  obtain rfl := hc.unique h hd
  exact ca.unique h da

theorem regionTail (h : Models s) {P : M} (r : Tower.Region s W P U) : Tail s W U := by
  refine ⟨fun _ hx => ((r _).mp hx).1,?_⟩
  intro x y i k l hx hy px py kl
  obtain ⟨_,i',k',m,px',hm,le⟩ := (r _).mp hx
  obtain ⟨rfl,rfl⟩ := px.unique h px'
  refine (r y).mpr ⟨hy,i,l,m,py,hm,?_⟩
  rcases kl with rfl|sc
  · exact le
  · exact .inr ((sc m).mpr le.symm)

end ZF.Ray
