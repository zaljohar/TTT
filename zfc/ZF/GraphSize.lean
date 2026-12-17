import ZF.GraphColours

/-! Direct embeddings into each colour class. This verifies the carrier
size comparison needed before matching ranks, without cardinal arithmetic. -/
namespace ZF.Ray
open Stage
variable {M : Type} (s : Str M)

def IntoColour (X W c f : M) :=
  (∀ z, s.mem z f → ∃ x y, z = s.pair x y ∧ s.mem x X ∧ s.mem y W ∧ Col s y c) ∧
  (∀ x, s.mem x X → ∃ y, Graph s f x y) ∧
  ∀ x y x' y', Graph s f x y → Graph s f x' y' → (x = x' ↔ y = y')

def FullClasses (N C W : M) :=
  ∀ c, s.mem c C → (∃ f, IntoColour s W W c f) ∧ ∃ g, IntoColour s N W c g

def Image (c x y : M) :=
  ∃ i j t b U, x = Point s i t b U ∧ Succ s i j ∧ y = Point s j c x s.zero

variable {s} {N B C F S W E : M} {c : M}

theorem imageEq (h : Models s) {x x' y y' : M}
    (hy : Image s c x y) (hy' : Image s c x' y') : x = x' ↔ y = y' := by
  obtain ⟨i,j,t,b,U,hx,hj,rfl⟩ := hy
  obtain ⟨i',j',t',b',U',hx',hj',rfl⟩ := hy'
  constructor
  · intro e
    obtain rfl := e
    obtain ⟨rfl,_,_,_⟩ := (point_inj h).mp (hx.symm.trans hx')
    exact succEq h hj hj' ▸ rfl
  · exact fun e => ((point_inj h).mp e).2.2.1

theorem fullClasses (h : Models s) (b : Built s N B C F S W E) : FullClasses s N C W := by
  intro c hc
  constructor
  · have ih (x : M) (hx : s.mem x W) : ∃! z, ∃ y, z = s.pair x y ∧ Image s c x y := by
      obtain ⟨i,_,_,_,t,a,U,_,_,_,he⟩ := (b.vertices x).mp hx
      obtain ⟨j,hj⟩ := h.adjoin i i
      let w := Point s j c x s.zero
      have im : Image s c x w := ⟨i,j,t,a,U,he,hj,rfl⟩
      refine ⟨s.pair x w,⟨w,rfl,im⟩,?_⟩
      rintro z ⟨y,rfl,hy⟩
      exact congrArg (s.pair x) ((imageEq h hy im).mp rfl)
    obtain ⟨f,hf⟩ : ∃ f, ∀ z, s.mem z f ↔ ∃ x, s.mem x W ∧ ∃ y,
        z = s.pair x y ∧ Image s c x y := by
      replace_fo h
      exact ih
    have ev {x y : M} (hy : Graph s f x y) : Image s c x y := by
      obtain ⟨u,_,v,e,hu⟩ := (hf _).mp hy
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
      exact hu
    refine ⟨f,?_,?_,fun _ _ _ _ hu hv => imageEq h (ev hu) (ev hv)⟩
    · intro z hz
      obtain ⟨x,hx,y,rfl,i,j,t,a,U,rfl,hj,rfl⟩ := (hf z).mp hz
      have ni := (b.time h hx).1
      have nj := succNum h ni hj
      obtain ⟨D,hD⟩ := getAddr b.addresses nj
      have tag := b.earlier h nj hD hx (succMem hj)
      exact ⟨_,_,rfl,hx,b.point nj hD hc tag (fun a e => (h.empty _ e).elim),_,_,_,rfl⟩
    · intro x hx
      obtain ⟨_,⟨y,rfl,hy⟩,_⟩ := ih x hx
      exact ⟨y,(hf _).mpr ⟨x,hx,y,rfl,hy⟩⟩
  · obtain ⟨f,hf⟩ : ∃ f, ∀ z, s.mem z f ↔ ∃ x, s.mem x N ∧
        z = s.pair x (Point s s.zero c x s.zero) := by
      replace_fo h
      exact fun x _ => ⟨_,rfl,fun _ e => e⟩
    have ev {x y : M} (hy : Graph s f x y) : y = Point s s.zero c x s.zero := by
      obtain ⟨u,_,e⟩ := (hf _).mp hy
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
      rfl
    refine ⟨f,?_,fun x hx => ⟨_,(hf _).mpr ⟨x,hx,rfl⟩⟩,?_⟩
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := (hf z).mp hz
      have hd := (b.addresses.2.2.1 N).mpr rfl
      exact ⟨_,_,rfl,hx,b.point (numZero s) hd hc hx (fun _ e => (h.empty _ e).elim),_,_,_,rfl⟩
    · intro x y u v e e'
      rw [ev e,ev e',point_inj h]
      simp

end ZF.Ray
