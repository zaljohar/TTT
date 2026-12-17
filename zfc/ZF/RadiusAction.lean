import ZF.RadiusBalls
import ZF.TowerLifts

/-! Agreement on a support determines the action at every internal rank. -/
namespace ZF.Ray
open Stage
variable {M : Type} (s : Str M)

def Agreeing (G W Y B : M) :=
  ∀ x F g j y z, s.mem x Y → Tower.Fin s W F → Holds s G B x F →
    s.mem g G → s.mem j G → (∀ a b, s.mem a F → Graph s g a b → Graph s j a b) →
    Tower.act s B g x y → Tower.act s B j x z → s.mem y Y → s.mem z Y → y = z

variable {s} {W E G A S X Y B f n U : M}

theorem identityAuto (h : Models s) (ag : Automorphisms s W E G A) :
    ∃ g, s.mem g G ∧ Fixes s g W := by
  obtain ⟨g,hg⟩ : ∃ g, ∀ z, s.mem z g ↔ ∃ x, s.mem x W ∧ z = s.pair x x := by
    replace_fo h
    exact fun x hx => ⟨_,rfl,fun _ e => e⟩
  have fx : Fixes s g W := fun x hx => (hg _).mpr ⟨x,hx,rfl⟩
  have eq {x y} (a : Graph s g x y) : x = y := by
    obtain ⟨z,_,e⟩ := (hg _).mp a
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    rfl
  refine ⟨g,(ag.1 _).mpr ⟨?_,fun x hx => ⟨x,fx x hx⟩,fun y hy => ⟨y,fx y hy⟩,?_⟩,fx⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := (hg _).mp ht
    exact ⟨x,x,rfl,hx,hx,fun _ => Iff.rfl⟩
  · intro x y u v a b
    rw [eq a,eq b]
    exact ⟨Iff.rfl,Iff.rfl⟩

theorem agreeing (h : Models s) (ag : Automorphisms s W E G A) (_t : Tail s W X)
    (sf : Tower.Sequence s G S X A f) (nn : Num s n) (vx : Tower.value s f n Y B) :
    Agreeing s G W Y B := by
  obtain ⟨_,_,vy,ac,_,inv,prod⟩ := sf.2.1 _ nn
  obtain ⟨rfl,rfl⟩ := Orbit.eqValue h sf nn vx vy
  intro x F g j y z hx ff holds hg hj eq gx jx hy hz
  obtain ⟨r,hr⟩ := reverse_data h j
  have ga := (ag.1 _).mp hg
  have ja := (ag.1 _).mp hj
  have hrG := (ag.1 r).mpr (ja.reverse h hr)
  obtain ⟨k,ka,hk⟩ := ga.compose h (ja.reverse h hr)
  have hkG := (ag.1 _).mpr ka
  have fk : Fixes s k F := by
    intro t ht
    obtain ⟨b,tb⟩ := ga.2.1 t (ff.1 _ ht)
    exact (hk _ _).mpr ⟨b,tb,(hr.2 _ _).mpr (eq _ _ ht tb)⟩
  have ik : Tower.Inverse s Y B j r := by
    apply inv j r hj hrG
    intro u v _ _
    simp only [ag.2,hj,hrG,true_and,hr.2]
  have pr : Tower.Product s Y B g r k := by
    apply prod g r k hg hrG hkG
    intro u v w _ _ _ gu rv
    exact (ag.2 _ _ _).mpr ⟨hkG,(hk _ _).mpr
      ⟨v,((ag.2 _ _ _).mp gu).2,((ag.2 _ _ _).mp rv).2⟩⟩
  obtain ⟨u,hu,ry⟩ := (ac.1 _ hrG).1 _ hy
  obtain rfl := (ac.1 _ hkG).2.2.1 _ _ _ hx hu hx (pr _ _ _ hx hy hu gx ry) (holds k hkG fk)
  exact (ac.1 _ hj).2.2.1 _ _ _ hu hy hz ((ik _ _ hu hy).mpr ry) jx

theorem rankFacts (h : Models s) (ss : Tower.Supports s G W A S) (t : Tail s W X)
    (sf : Tower.Sequence s G S X A f) (nn : Num s n) (vx : Tower.value s f n Y B) :
    Tower.Action s G S Y B ∧ Tower.Fixed s G S Y B := by
  obtain ⟨_,_,vy,ac,fx,_⟩ := sf.2.1 _ nn
  obtain ⟨rfl,rfl⟩ := Orbit.eqValue h sf nn vx vy
  exact ⟨ac,fx (.inr (fun x hx => Tower.fixed h ss x (t.1 _ hx)))⟩

theorem Trim.localize (tr : Trim s G W U Y B) (h : Models s) (ag : Automorphisms s W E G A)
    (ss : Tower.Supports s G W A S) (fx : Tower.Fixed s G S Y B) : Local s G W U Y B := by
  intro x hx
  obtain ⟨Z,hZ,st⟩ := fx x hx
  obtain ⟨F,hF,hf⟩ := (ss _).mp hZ
  obtain ⟨T,hT⟩ : ∃ T, ∀ t, s.mem t T ↔ s.mem t F ∧ s.mem t U := by separate_fo h
  refine ⟨T,finSub h hF (fun _ e => ((hT _).mp e).1),fun _ e => ((hT _).mp e).2,?_⟩
  intro g hg fix
  refine tr _ _ hx hF ?_ g hg (fun w hw hu => fix w ((hT _).mpr ⟨hw,hu⟩))
  exact fun j hj fj => st j hj ((hf j).mpr ⟨hj,fun t ht => (ag.2 _ _ _).mpr ⟨hj,fj t ht⟩⟩)

end ZF.Ray
