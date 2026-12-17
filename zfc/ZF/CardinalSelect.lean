import ZF.CardinalSB

/-!
Uniform selection of bijections with a single fixed carrier. Families of
candidates consist of clean graphs and can therefore be bounded by one
double power set. No simultaneous external choice is needed.
-/
namespace ZF.Tower
open Stage
variable {M : Type} (s : Str M)

/-- The table L selects exactly one coordinate bijection for each
eligible rank carrier Y, irrespective of how often it occurs. -/
def Selected (W L Y : M) :=
  ∃ p, CleanBij s W Y p ∧ ∀ q, Graph s L Y q ↔ q = p

namespace Select

def Candidates (W Y D : M) := ∀ p, s.mem p D ↔ CleanBij s W Y p

def Selects (W c Y p : M) := ∃ D, Candidates s W Y D ∧ Graph s c D p

variable {s} {W Y A L B : M}

/-- Projecting from an internal Kuratowski pair requires two unions. -/
theorem factors (h : Models s) (K : M) :
    ∃ P, ∀ x y, Graph s K x y → s.mem x P ∧ s.mem y P := by
  obtain ⟨U,hu⟩ := h.union K
  obtain ⟨P,hp⟩ := h.union U
  refine ⟨P,fun x y hg => ?_⟩
  obtain ⟨z,hz⟩ := h.pairing x y
  have zm := (hu z).mpr ⟨s.pair x y,hg,(h.kap x y z).mpr (.inr hz)⟩
  exact ⟨(hp x).mpr ⟨z,zm,(hz x).mpr (.inl rfl)⟩,(hp y).mpr ⟨z,zm,(hz y).mpr (.inr rfl)⟩⟩

theorem carriers (h : Models s) (K : M) :
    ∃ A, ∀ X f, Graph s K X f → s.mem X A ∧ ∀ n Y B, value s f n Y B → s.mem Y A := by
  obtain ⟨V,hv⟩ := factors h K
  obtain ⟨U,hu⟩ := h.union V
  obtain ⟨R,hr⟩ := factors h U
  obtain ⟨P,hp⟩ := factors h R
  obtain ⟨A,ha⟩ := h.binUnion V P
  refine ⟨A,fun X f hx => ⟨(ha _).mpr (.inl (hv X f hx).1),?_⟩⟩
  intro n Y B v
  have hm : Graph s U n (s.pair Y B) := (hu _).mpr ⟨f,(hv X f hx).2,v⟩
  exact (ha Y).mpr (.inr (hp _ _ (hr _ _ hm).2).1)

theorem bound (h : Models s) (W A : M) :
    ∃ B, ∀ Y p, s.mem Y A → CleanBij s W Y p → s.mem p B := by
  obtain ⟨U,hu⟩ := h.union A
  obtain ⟨V,hv⟩ := TreeRec.pairBox h W U
  obtain ⟨P,hp⟩ := h.power V
  refine ⟨P,fun Y p hy cp => (hp _).mpr ?_⟩
  intro t ht
  obtain ⟨x,y,rfl,hx,hy'⟩ := cp.2 t ht
  exact hv _ _ hx ((hu y).mpr ⟨Y,hy,hy'⟩)

theorem candidates (h : Models s) (bd : ∀ Y p, s.mem Y A → CleanBij s W Y p → s.mem p B)
    (hy : s.mem Y A) : ∃ D, Candidates s W Y D ∧ Sub s D B := by
  obtain ⟨D,hd⟩ : ∃ D, ∀ p, s.mem p D ↔ s.mem p B ∧ CleanBij s W Y p := by
    separate_fo h
  exact ⟨D,fun p => (hd p).trans ⟨And.right,fun hp => ⟨bd _ _ hy hp,hp⟩⟩,
    fun _ hp => ((hd _).mp hp).1⟩

theorem coordinates (h : Models s) (W A : M) :
    ∃ L, ∀ Y, s.mem Y A → Embeds s W Y → Embeds s Y W → Selected s W L Y := by
  obtain ⟨B,hb⟩ := bound h W A
  obtain ⟨P,hp⟩ := h.power B
  obtain ⟨c,hc⟩ := h.choice P
  obtain ⟨Q,hq⟩ := TreeRec.pairBox h A B
  obtain ⟨L,hl⟩ : ∃ L, ∀ t, s.mem t L ↔ s.mem t Q ∧
      ∃ Y p, t = s.pair Y p ∧ s.mem Y A ∧ s.mem p B ∧ Selects s W c Y p := by
    separate_fo h
  refine ⟨L,fun Y hy wy yw => ?_⟩
  obtain ⟨p,bi⟩ := bernstein h W Y wy yw
  obtain ⟨D,hd,db⟩ := candidates h hb hy
  obtain ⟨z,hz,he⟩ := hc D ((hp _).mpr db) ⟨p,(hd p).mpr bi⟩
  refine ⟨z,(hd z).mp hz,fun q => ⟨?_,?_⟩⟩
  · intro g
    obtain ⟨_,Y',p',eq,_,_,E,hE,ec⟩ := (hl _).mp g
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    have de : E = D := h.ext fun w => (hE w).trans (hd w).symm
    exact (he _).mp (de ▸ ec)
  · rintro rfl
    exact (hl _).mpr ⟨hq _ _ hy (db _ hz),Y,q,rfl,hy,db _ hz,D,hd,(he _).mpr rfl⟩


theorem selected_upper (h : Models s) (hy : Selected s W L Y) : Embeds s Y W := by
  obtain ⟨p,⟨bi,_⟩,_⟩ := hy
  obtain ⟨Q,hq⟩ := TreeRec.pairBox h Y W
  obtain ⟨R,hr⟩ : ∃ R, ∀ t, s.mem t R ↔ s.mem t Q ∧
      ∃ y x, t = s.pair y x ∧ Graph s p x y := by separate_fo h
  have rev (a b) (e : Graph s R a b) : Graph s p b a := by
    obtain ⟨_,u,v,eq,t⟩ := (hr _).mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact t
  refine ⟨R,?_,?_⟩
  · intro y hY
    obtain ⟨x,hx,e⟩ := bi.2.1 y hY
    exact ⟨x,hx,(hr _).mpr ⟨hq _ _ hY hx,y,x,rfl,e⟩⟩
  · intro a b x y ha hb hx hy ea eb
    constructor
    · rintro rfl
      exact bi.2.2.2 _ _ _ hx hy ha (rev _ _ ea) (rev _ _ eb)
    · rintro rfl
      exact bi.2.2.1 _ _ _ hx ha hb (rev _ _ ea) (rev _ _ eb)

theorem subset_embed (h : Models s) (hy : Sub s Y W) : Embeds s Y W := by
  obtain ⟨Q,hq⟩ := TreeRec.pairBox h Y W
  obtain ⟨R,hr⟩ : ∃ R, ∀ t, s.mem t R ↔ s.mem t Q ∧ ∃ y, t = s.pair y y := by separate_fo h
  have eq (a b) (e : Graph s R a b) : a = b := by
    obtain ⟨_,z,eq⟩ := (hr _).mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    rfl
  refine ⟨R,fun y hY => ⟨y,hy _ hY,(hr _).mpr ⟨hq _ _ hY (hy _ hY),y,rfl⟩⟩,?_⟩
  intro x y a b _ _ _ _ ea eb
  rw [eq _ _ ea,eq _ _ eb]

end Select
end ZF.Tower
