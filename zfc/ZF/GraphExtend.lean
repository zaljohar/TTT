import ZF.GraphReverse
import ZF.GraphBuild
import ZF.BackForthRay

/-! The alternating extension on the internal time slices. -/
namespace ZF.Ray
open Stage

variable {M : Type} (s : Str M)
def LeftExtension (C F W E : M) :=
  ∀ R f i, Compatible s R → BoundedIso s C F W E R f → Num s i →
    ∃ g, BoundedIso s C F W E R g ∧ Sub s f g ∧
      ∀ x, AtTime s C F i x → Eligible s C R x → ∃ y, Graph s g x y

variable {s} {N B C F S W E R f U X Y T : M}

theorem empty_iso (h : Models s) : BoundedIso s C F W E R s.zero :=
  ⟨fun z hz => (h.empty z hz).elim, fun _ _ _ _ hxy => (h.empty _ hxy).elim,
    s.zero,numZero s,fun _ _ hxy => (h.empty _ hxy).elim⟩

theorem extend_both (h : Models s) (built : Built s N B C F S W E)
    (ext : LeftExtension s C F W E) (compat : Compatible s R)
    (hU : ∀ f, s.mem f U ↔ BoundedIso s C F W E R f)
    (hX : ∀ x, s.mem x X ↔ s.mem x W ∧ Eligible s C R x)
    (hY : ∀ y, s.mem y Y ↔ s.mem y W ∧ Right s C R y)
    (ht : ∀ i x, Graph s T i x ↔ Num s i ∧ AtTime s C F i x) :
    BackForth.Extensions s U X Y T := by
  intro i hi k hk
  obtain ⟨g,ig,kg,cover⟩ := ext R k i compat ((hU k).mp hk) hi
  obtain ⟨P,rp⟩ := reverse_data h R
  obtain ⟨g',rg⟩ := reverse_data h g
  obtain ⟨l,il,gl,cover'⟩ := ext P g' i (rp.compat compat) (reverse_iso h rp.2 ig rg) hi
  obtain ⟨j,rj⟩ := reverse_data h l
  have ij := reverse_iso (R' := R) h (fun a b => (rp.2 b a).symm) il rj
  have keep (x y) (hxy : Graph s g x y) : Graph s j x y :=
    (rj.2 y x).mpr (gl _ ((rg.2 x y).mpr hxy))
  refine ⟨j,(hU _).mpr ij,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,y,rfl,_⟩ := ig.1 _ (kg _ hz)
    exact keep x y (kg _ hz)
  · intro x hx tx
    obtain ⟨y,hy⟩ := cover x ((ht i x).mp tx).2 ((hX x).mp hx).2
    obtain ⟨wx,wy,a,b,ca,cb,ab⟩ := ig.entry h hy
    exact ⟨y,(hY y).mpr ⟨wy,a,b,cb,ca.in_palette h built.vertices wx,ab⟩,keep _ _ hy⟩
  · intro y hy ty
    obtain ⟨x,hx⟩ := cover' y ((ht i y).mp ty).2 ((rp.go_back y).mpr ((hY y).mp hy).2)
    have e := (rj.2 y x).mpr hx
    obtain ⟨wx,wy,a,b,ca,cb,ab⟩ := ij.entry h e
    exact ⟨x,(hX x).mpr ⟨wx,a,b,ca,cb.in_palette h built.vertices wy,ab⟩,e⟩

theorem unbounded_extension (h : Models s) (built : Built s N B C F S W E)
    (ext : LeftExtension s C F W E)
    (expand : ∀ U X Y P T, s.mem P U → BackForth.Times s T X → BackForth.Times s T Y →
      BackForth.Extensions s U X Y T → ∃ g, BackForth.Total s U X Y P g)
    (compat : Compatible s R) (hf : BoundedIso s C F W E R f) :
    ∃ g, Mutual s C W E R f g := by
  obtain ⟨X,hX⟩ : ∃ X, ∀ x, s.mem x X ↔ s.mem x W ∧ Eligible s C R x := by separate_fo h
  obtain ⟨Y,hY⟩ : ∃ Y, ∀ y, s.mem y Y ↔ s.mem y W ∧ Right s C R y := by separate_fo h
  obtain ⟨U,hU⟩ := isoFamily h C F W E R
  obtain ⟨T,hT⟩ := BackForth.timeGraph h built.omega built.vertices
  have tx := BackForth.rayTimes (X := X) built.omega built.vertices hT (fun _ z => ((hX _).mp z).1)
  have ty := BackForth.rayTimes (X := Y) built.omega built.vertices hT (fun _ z => ((hY _).mp z).1)
  obtain ⟨g,inc,left,right,all⟩ := expand U X Y f T ((hU _).mpr hf) tx ty
    (extend_both h built ext compat hU hX hY hT)
  refine ⟨g,inc,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨k,hk,zk,_⟩ := all z z hz hz
    exact ((hU k).mp hk).1 _ zk
  · intro x y u v e p
    obtain ⟨k,hk,ek,pk⟩ := all _ _ e p
    exact ((hU k).mp hk).2.1 x y u v ek pk
  · intro x hx ex
    obtain ⟨y,_,hy⟩ := left x ((hX x).mpr ⟨hx,ex⟩)
    exact ⟨y,hy⟩
  · intro y hy ey
    obtain ⟨x,_,hx⟩ := right y ((hY y).mpr ⟨hy,ey⟩)
    exact ⟨x,hx⟩

end ZF.Ray
