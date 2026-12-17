import ZF.TowerLower
import ZF.TowerBridge

/-!
# Internal Schröder–Bernstein

The two embeddings only have prescribed behaviour on their respective
source and target sets. The resulting bijection has no stray graph pairs.
Separation constructs a fixed point inside the source set.
-/

namespace ZF.Tower
open Stage
variable {M : Type} (s : Str M)

def CleanBij (W X p : M) : Prop :=
  Bij s W X p ∧ ∀ t, s.mem t p → ∃ x y, t = s.pair x y ∧ s.mem x W ∧ s.mem y X

def Bernstein : Prop :=
  ∀ W X, Embeds s W X → Embeds s X W → ∃ p, CleanBij s W X p

namespace SB

/-- Every predecessor of x under g is reached from D under f. If x lies
outside the image of g, this is vacuous. -/
def Test (X f g D x : M) : Prop :=
  ∀ y, s.mem y X → Graph s g y x → ∃ z, s.mem z D ∧ Graph s f z y

def Pre (W X f g D : M) : Prop :=
  ∀ x, s.mem x W → Test s X f g D x → s.mem x D

variable {s} {W X f g D x y : M}

theorem mono {A B : M} (le : Sub s A B) (ht : Test s X f g A x) :
    Test s X f g B x := by
  intro u hu gu
  obtain ⟨z,hz,hf⟩ := ht u hu gu
  exact ⟨z,le _ hz,hf⟩

theorem fixed (h : Models s) (W X f g : M) :
    ∃ D, ∀ x, s.mem x D ↔ s.mem x W ∧ Test s X f g D x := by
  obtain ⟨L,hl⟩ : ∃ L, ∀ x, s.mem x L ↔ s.mem x W ∧
      ∀ A, Pre s W X f g A → s.mem x A := by separate_fo h
  have least (A) (pa : Pre s W X f g A) : Sub s L A :=
    fun _ hz => ((hl _).mp hz).2 A pa
  have pre : Pre s W X f g L :=
    fun x hx ht => (hl _).mpr ⟨hx,fun A pa => pa _ hx (mono (least A pa) ht)⟩
  obtain ⟨B,hb⟩ : ∃ B, ∀ x, s.mem x B ↔ s.mem x W ∧ Test s X f g L x := by
    separate_fo h
  have bl : Sub s B L :=
    fun x hx => pre x ((hb _).mp hx).1 ((hb _).mp hx).2
  have pb : Pre s W X f g B :=
    fun x hx ht => (hb _).mpr ⟨hx,mono bl ht⟩
  exact ⟨L,fun x => ⟨fun hx => (hb _).mp (least B pb _ hx),fun e => pre x e.1 e.2⟩⟩

def Route (s : Str M) (D f g x y : M) :=
  (s.mem x D ∧ Graph s f x y) ∨ (¬ s.mem x D ∧ Graph s g y x)

theorem routeGraph (h : Models s) (W X D f g : M) :
    ∃ p, (∀ t, s.mem t p → ∃ a b, t = s.pair a b ∧ s.mem a W ∧ s.mem b X) ∧
      ∀ a b, s.mem a W → s.mem b X → (Graph s p a b ↔ Route s D f g a b) := by
  obtain ⟨U,hu⟩ := TreeRec.pairBox h W X
  obtain ⟨p,hp⟩ : ∃ p, ∀ t, s.mem t p ↔ s.mem t U ∧
      ∃ a b, t = s.pair a b ∧ s.mem a W ∧ s.mem b X ∧ Route s D f g a b := by separate_fo h
  refine ⟨p,?_,fun a b ha hb => ⟨?_,fun hr => (hp _).mpr ⟨hu _ _ ha hb,a,b,rfl,ha,hb,hr⟩⟩⟩
  · intro t ht
    obtain ⟨_,a,b,e,ha,hb,_⟩ := (hp _).mp ht
    exact ⟨a,b,e,ha,hb⟩
  · intro ht
    obtain ⟨_,x,y,e,_,_,hr⟩ := (hp _).mp ht
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact hr

end SB
open SB
variable {s} {W X : M}

theorem bernstein (h : Models s) : Bernstein s := by
  intro W X wx xw
  obtain ⟨f,hf,fi⟩ := wx
  obtain ⟨g,hg,gi⟩ := xw
  obtain ⟨D,hd⟩ := SB.fixed h W X f g
  obtain ⟨p,clean,hp⟩ := routeGraph h W X D f g
  have cross {x y a} (hy : s.mem y W) (ha : s.mem a X)
      (dx : s.mem x D) (fx : Graph s f x a) (gy : Graph s g a y) : s.mem y D := by
    refine (hd y).mpr ⟨hy,fun b hb gb => ?_⟩
    have e := (gi _ _ _ _ hb ha hy hy gb gy).mpr rfl
    exact ⟨x,dx,e.symm ▸ fx⟩
  refine ⟨p,⟨?_,?_,?_,?_⟩,clean⟩
  · intro x hx
    by_cases dx : s.mem x D
    · obtain ⟨a,ha,fx⟩ := hf x hx
      exact ⟨a,ha,(hp _ _ hx ha).mpr (.inl ⟨dx,fx⟩)⟩
    · have ex : ∃ a, s.mem a X ∧ Graph s g a x := by
        by_contra hn
        exact dx ((hd _).mpr ⟨hx,fun a ha ga => (hn ⟨a,ha,ga⟩).elim⟩)
      obtain ⟨a,ha,ga⟩ := ex
      exact ⟨a,ha,(hp _ _ hx ha).mpr (.inr ⟨dx,ga⟩)⟩
  · intro a ha
    obtain ⟨x,hx,ga⟩ := hg a ha
    by_cases dx : s.mem x D
    · obtain ⟨y,dy,fy⟩ := ((hd x).mp dx).2 a ha ga
      have hy := ((hd _).mp dy).1
      exact ⟨y,hy,(hp _ _ hy ha).mpr (.inl ⟨dy,fy⟩)⟩
    · exact ⟨x,hx,(hp _ _ hx ha).mpr (.inr ⟨dx,ga⟩)⟩
  · intro x a b hx ha hb xa xb
    rcases (hp _ _ hx ha).mp xa with ⟨dx,fx⟩|⟨dx,ga⟩ <;>
      rcases (hp _ _ hx hb).mp xb with ⟨dx',fy⟩|⟨dx',gb⟩
    · exact (fi _ _ _ _ hx hx ha hb fx fy).mp rfl
    · exact (dx' dx).elim
    · exact (dx dx').elim
    · exact (gi _ _ _ _ ha hb hx hx ga gb).mpr rfl
  · intro x y a hx hy ha xa ya
    rcases (hp _ _ hx ha).mp xa with ⟨dx,fx⟩|⟨dx,gx⟩ <;>
      rcases (hp _ _ hy ha).mp ya with ⟨dy,fy⟩|⟨dy,gy⟩
    · exact (fi _ _ _ _ hx hy ha ha fx fy).mpr rfl
    · exact (dy (cross hy ha dx fx gy)).elim
    · exact (dx (cross hx ha dy fy gx)).elim
    · exact (gi _ _ _ _ ha ha hx hy gx gy).mp rfl

theorem schroederBernstein (h : Models s) (wx : Embeds s W X) (xw : Embeds s X W) :
    ∃ p, Bij s W X p := by
  obtain ⟨p,bi,_⟩ := bernstein h W X wx xw
  exact ⟨p,bi⟩

def bernsteinSentence : Sentence Bernstein := by reify_fo
theorem bernstein_closed : bernsteinSentence.form.Closed := by check_fo_closed
theorem pure_bernstein : Proves PureZFC (purify bernsteinSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro U _ r hr v
  exact (bernsteinSentence.correct r v).mpr (bernstein hr)

end ZF.Tower
