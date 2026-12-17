import ZF.GraphExtend
import ZF.BackForth
import ZF.Slice

/-! Every compatible correspondence of colours extends a partial graph
isomorphism bounded in the model's time order. Equality of colours gives
homogeneity. A different colour correspondence gives the upward shift. -/
namespace ZF.Ray
open Stage
variable {M : Type} {s : Str M} {N B C F S W E R f : M}

theorem homogeneous (h : Models s) (built : Built s N B C F S W E)
    (compat : Compatible s R) (hf : BoundedIso s C F W E R f) :
    ∃ g, Mutual s C W E R f g :=
  unbounded_extension h built
    (fun _ _ _ hr hg hi => extend_left h built hr hg hi)
    (fun _ _ _ _ _ => BackForth.expand h) compat hf

def Diag (s : Str M) (C R : M) := ∀ a b, Graph s R a b ↔ s.mem a C ∧ a = b

def Homogeneous (s : Str M) (C F W E : M) :=
  ∀ R f, Compatible s R → BoundedIso s C F W E R f → ∃ g, Mutual s C W E R f g

def ColourAutos (s : Str M) (C F W E : M) :=
  ∃ R, Diag s C R ∧ ∀ f, BoundedIso s C F W E R f → ∃ g, Mutual s C W E R f g ∧
    (∀ x, s.mem x W → ∃ y, Graph s g x y) ∧ (∀ y, s.mem y W → ∃ x, Graph s g x y)

theorem autos (h : Models s) (built : Built s N B C F S W E) :
    ColourAutos s C F W E := by
  obtain ⟨Box,hBox⟩ := TreeRec.pairBox h C C
  obtain ⟨I,hI⟩ : ∃ I, ∀ z, s.mem z I ↔ s.mem z Box ∧
      ∃ a, s.mem a C ∧ z = s.pair a a := by separate_fo h
  have hi : Diag s C I := by
    intro a b
    refine (hI _).trans ⟨?_,?_⟩
    · rintro ⟨_,k,hk,e⟩
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
      exact ⟨hk,rfl⟩
    · rintro ⟨ha,rfl⟩
      exact ⟨hBox a a ha ha,a,ha,rfl⟩
  have cp : Compatible s I := by
    intro a b c d ab cd
    rw [((hi a b).mp ab).2,((hi c d).mp cd).2]
  refine ⟨I,hi,fun k hk => ?_⟩
  obtain ⟨g,hg⟩ := homogeneous h built cp hk
  have color (x) (hx : s.mem x W) : ∃ d, Col s x d ∧ s.mem d C ∧ Graph s I d d := by
    obtain ⟨i,_,_,_,d,b,t,hd,_,_,e⟩ := (built.vertices x).mp hx
    exact ⟨d,⟨i,b,t,e⟩,hd,(hi d d).mpr ⟨hd,rfl⟩⟩
  refine ⟨g,hg,?_,?_⟩
  · intro x hx
    obtain ⟨d,hd,rest⟩ := color x hx
    exact hg.2.2.2.1 x hx ⟨d,d,hd,rest⟩
  · intro y hy
    obtain ⟨d,hd,rest⟩ := color y hy
    exact hg.2.2.2.2 y hy ⟨d,d,hd,rest⟩

def RichGraph (s : Str M) :=
  ∃ N B C F S W E, Built s N B C F S W E ∧ Homogeneous s C F W E ∧ ColourAutos s C F W E

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
def richSentence : Sentence RichGraph := by reify_fo

theorem rich_closed : richSentence.form.Closed := by check_fo_closed

theorem rich (h : Models s) : RichGraph s := by
  obtain ⟨N,B,C,F,S,W,E,b⟩ := build h
  exact ⟨N,B,C,F,S,W,E,b,fun _ _ => homogeneous h b,autos h b⟩

theorem pure_homogeneity : Proves PureZFC (purify richSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ r hr v
  exact (richSentence.correct r v).mpr (rich hr)

end ZF.Ray
