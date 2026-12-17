import Direct.Graph
import Direct.Framework

/-! A concrete family of coloured rays, including all automorphisms, shifts and sizes. -/
namespace Direct
open Cardinal
noncomputable section

def B : ℕ → Type
  | 0 => ℕ
  | n+1 => Set (B n)

theorem card_B (n : ℕ) : #(B n) = b n := by
  induction n with
  | zero => exact mk_nat
  | succ n ih => rw [B, mk_set, ih, b]

namespace Realization

/-- Each level has one default colour. Level zero on ray l ≥ 2 has b l additional colours. -/
abbrev Extra := (l : {l : ℕ // 2 ≤ l}) × B l.val
abbrev Palette := (ℕ × ℕ) ⊕ Extra

def ray : Palette → ℕ
  | .inl (i,_) => i
  | .inr ⟨i,_⟩ => i.val

def lev : Palette → ℕ
  | .inl (_,k) => k
  | .inr _ => 0

def up (c : Palette) : Palette := .inl (ray c,lev c + 1)

theorem pos (c d : Palette) (r : ray c = ray d) (l : lev c = lev d) (p : 0 < lev c) :
    c = d := by
  rcases c with ⟨i,j⟩ | c <;> rcases d with ⟨k,m⟩ | d <;>
    simp only [ray,lev] at r l p <;> simp [r,l] <;> omega

def allow (c d : Palette) : Prop :=
  ray c = ray d ∧ (lev c = lev d + 1 ∨ lev d = lev c + 1)

theorem asymm : Symmetric allow := fun _ _ h => ⟨h.1.symm,h.2.symm⟩

abbrev W := Layer.Vertex Palette
abbrev E := Layer.edge allow
abbrev col : W → Palette := Layer.Vertex.colour

def autos : Subgroup (Equiv.Perm W) where
  carrier := {e | (∀ x, col (e x) = col x) ∧ (∀ x y, E (e x) (e y) ↔ E x y)}
  one_mem' := ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩
  mul_mem' := by
    intro g h pg ph
    exact ⟨fun x => (pg.1 (h x)).trans (ph.1 x),
      fun x y => (pg.2 (h x) (h y)).trans (ph.2 x y)⟩
  inv_mem' := by
    intro g pg
    constructor
    · intro x
      simpa using (pg.1 (g.symm x)).symm
    · intro x y
      simpa using (pg.2 (g.symm x) (g.symm y)).symm

theorem graph : GraphLaws autos W Palette col E allow where
  symm := Layer.edge_symm _ asymm
  irrefl := Layer.edge_irrefl _
  allowed := Layer.edge_perm _
  colour_smul := fun g => g.property.1
  edge_smul := fun g => g.property.2
  fresh := Layer.freshPoint _
  extend := by
    intro f A fa fi fc fe
    obtain ⟨e,a,c,h⟩ := Layer.homogeneous allow asymm f A fa fi fc fe
    exact ⟨⟨e,c,h⟩,a⟩

theorem hasShift : ∃ σ : W → W, Function.Injective σ ∧
    (∀ x, col (σ x) = up (col x)) ∧
    (∀ x y, E (σ x) (σ y) ↔ E x y) ∧
    (∀ y, 0 < lev (col y) → ∃ x, σ x = y) := by
  have compat : ∀ ⦃a b c d : Palette⦄, b = up a → d = up c → (allow a c ↔ allow b d) := by
    rintro a _ c _ rfl rfl
    simp [allow,ray,lev,up]
  obtain ⟨σ,h,c,e,s⟩ := Layer.move allow (fun a b => b = up a) asymm compat
    (fun a => ⟨_,rfl⟩)
  refine ⟨σ,h,c,e,?_⟩
  intro y hy
  apply s
  refine ⟨.inl (ray (col y),lev (col y)-1),?_⟩
  refine pos _ _ ?_ ?_ hy
  · rfl
  exact (Nat.sub_add_cancel hy).symm


theorem bmono : Monotone b := by
  apply monotone_nat_of_le_succ
  intro n
  exact (Cardinal.cantor (b n)).le

theorem ble (n : ℕ) : ℵ₀ ≤ b n := bmono (Nat.zero_le n)

theorem size (l : ℕ) : b l ≤ #W := by
  let m := l+2
  let f : B m → W :=
    fun t => ⟨0,.inr ⟨⟨m,by dsimp [m];omega⟩,t⟩,ULift.up 0,fun _ => False⟩
  refine (bmono (show l ≤ m by dsimp [m];omega)).trans ?_
  rw [← card_B]
  apply mk_le_of_injective (f := f)
  intro x y h
  simpa [f,col] using congrArg col h

theorem large (c : Palette) : #{x : W // col x = c} = #W := by
  apply le_antisymm (mk_subtype_le _)
  obtain ⟨f,hf,hc⟩ := Layer.colourCopy c
  exact mk_le_of_injective (f := fun x => (⟨f x,hc x⟩ : {x : W // col x = c}))
    (fun _ _ h => hf (congrArg Subtype.val h))

private theorem paletteLo (p : ℕ → ℕ) : ℵ₀ ≤ #{c : Palette // p (ray c) ≤ lev c} := by
  let f (i : ℕ) : {c : Palette // p (ray c) ≤ lev c} := ⟨.inl (i,p i), le_rfl⟩
  rw [← mk_nat]
  exact mk_le_of_injective (f := f) (fun _ _ h => congrArg (fun a : {c : Palette // p (ray c) ≤ lev c} => ray a.val) h)

private theorem paletteHi (p : ℕ → ℕ) (n : ℕ)
    (hp : ∀ l, 2 ≤ l → (p l = 0 ↔ l < n)) :
    #{c : Palette // p (ray c) ≤ lev c} ≤ b (n-1) := by
  let g (l) (h : l < n) : B l ↪ B (n-1) :=
    Classical.choice ((le_def _ _).mp (by rw [card_B,card_B]; exact bmono (by omega)))
  let D := {c : Palette // p (ray c) ≤ lev c}
  let f : D → (ℕ × ℕ) ⊕ (ℕ × B (n-1)) :=
    fun x => match x with
    | ⟨.inl u,_⟩ => .inl u
    | ⟨.inr ⟨l,t⟩,h⟩ =>
      .inr (l.val, g l.val ((hp _ l.property).mp (Nat.eq_zero_of_le_zero h)) t)
  have fi : Function.Injective f := by
    rintro ⟨u|⟨l,t⟩,hx⟩ ⟨v|⟨k,s⟩,hy⟩ h
    · exact Subtype.ext (congrArg Sum.inl (Sum.inl.inj h))
    · contradiction
    · contradiction
    · have h' := Sum.inr.inj h
      have lk : l.val = k.val := congrArg Prod.fst h'
      have lk' : l = k := Subtype.ext lk
      subst k
      have ts : t = s := (g l.val ((hp _ l.property).mp (Nat.eq_zero_of_le_zero hx))).injective
        (congrArg Prod.snd h')
      subst s
      rfl
  apply (mk_le_of_injective fi).trans
  simp only [mk_sum, mk_prod, lift_id, mk_nat, card_B, aleph0_mul_aleph0]
  rw [Cardinal.mul_eq_max le_rfl (ble _),max_eq_right (ble _),Cardinal.add_eq_right (ble _) (ble _)]

theorem palette (p : ℕ → ℕ) (n : ℕ) (_hn : 0 < n)
    (hp : ∀ l, 2 ≤ l → (p l = 0 ↔ l < n)) :
    #{c : Palette // p (ray c) ≤ lev c} = (if n ≤ 2 then ℵ₀ else b (n-1)) := by
  split
  next h =>
    have h' (l : ℕ) (hl : 2 ≤ l) : p l = 0 ↔ l < 1 := by rw [hp _ hl];omega
    exact le_antisymm (paletteHi p 1 h') (paletteLo p)
  next h =>
    let m : {l : ℕ // 2 ≤ l} := ⟨n-1,by omega⟩
    have z : p m.val = 0 := (hp _ m.property).mpr (by dsimp [m];omega)
    let f : B m.val → {c : Palette // p (ray c) ≤ lev c} :=
      fun t => ⟨.inr ⟨m,t⟩,show p m.val ≤ 0 from le_of_eq z⟩
    refine le_antisymm (paletteHi p n hp) ?_
    rw [← card_B]
    apply mk_le_of_injective (f := f)
    intro x y e
    simpa [f] using congrArg Subtype.val e

end Realization

open Realization in
def realRays : Rays where
  G := autos
  W := W
  C := Palette
  colour := col
  edge := E
  allow := allow
  laws := graph
  ray := ray
  lev := lev
  next := up
  next_ray := fun _ => rfl
  next_lev := fun _ => rfl
  next_allow := fun _ => ⟨rfl,Or.inl rfl⟩
  allowed := by
    rintro c d ⟨e,r⟩
    exact ⟨e,by omega⟩
  pos := pos
  shift := Classical.choose hasShift
  inj := (Classical.choose_spec hasShift).1
  shift_col := (Classical.choose_spec hasShift).2.1
  onto := (Classical.choose_spec hasShift).2.2.2
  shift_edge := (Classical.choose_spec hasShift).2.2.1
  large := large
  size := size
  inhabited := ⟨.inl (0,0)⟩
  palette := palette

end
end Direct
