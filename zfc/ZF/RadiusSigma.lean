import ZF.RadiusLevel

/-! The raywise iterate of the specific upward shift. -/
namespace ZF.Ray
open Stage
variable {M : Type} (s : Str M)

def SigmaStep (W σ _i x y : M) :=
  (s.mem x W ∧ Graph s σ x y) ∨ (¬s.mem x W ∧ y=x)
def Advance (W σ d x y : M) := ∃ f, Iterates s x (SigmaStep s W σ) f ∧ Graph s f d y
def Slide (W σ P p : M) := ∀ t, s.mem t p ↔ ∃ x y i k d, t=s.pair x y ∧
  s.mem x W ∧ s.mem y W ∧ Position s x i k ∧ Graph s P i d ∧ Advance s W σ d x y

variable {s} {N L C D J W E σ P p x y i k d : M}

theorem slide (h : Models s) (_b : Built s N L C D J W E) (_us : UpIso s W E σ)
    (_pr : Tower.Profile s N P) : ∃ p, Slide s W σ P p := by
  obtain ⟨Z,hZ⟩ := TreeRec.pairBox h W W
  obtain ⟨p,hp⟩ : ∃ p, ∀ t, s.mem t p ↔ s.mem t Z ∧ ∃ x y i k d, t=s.pair x y ∧
      s.mem x W ∧ s.mem y W ∧ Position s x i k ∧ Graph s P i d ∧ Advance s W σ d x y := by
    separate_fo h
  refine ⟨p,fun t => (hp t).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨x,y,_,_,_,rfl,hx,hy,_⟩ := e
  exact hZ _ _ hx hy

theorem Slide.clean (sp : Slide s W σ P p) :
    ∀ z, s.mem z p → ∃ x y, z = s.pair x y ∧ s.mem x W ∧ s.mem y W := by
  intro z hz
  obtain ⟨x,y,_,_,_,e,hx,hy,_⟩ := (sp _).mp hz
  exact ⟨x,y,e,hx,hy⟩

theorem Slide.read (sp : Slide s W σ P p) (h : Models s) (xy : Graph s p x y) :
    s.mem x W ∧ s.mem y W ∧ ∃ i k d, Position s x i k ∧ Graph s P i d ∧ Advance s W σ d x y := by
  obtain ⟨_,_,i,k,d,e,hx,hy,t⟩ := (sp _).mp xy
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  exact ⟨hx,hy,i,k,d,t⟩

theorem Slide.atPos (sp : Slide s W σ P p) (h : Models s) (pr : Tower.Profile s N P)
    (xy : Graph s p x y) (px : Position s x i k) (pi : Graph s P i d) :
    Advance s W σ d x y := by
  obtain ⟨_,_,j,l,a,px',pi',e⟩ := sp.read h xy
  obtain ⟨rfl,rfl⟩ := px.unique h px'
  obtain rfl := pr.2.2 _ _ _ pi pi'
  exact e

end ZF.Ray
