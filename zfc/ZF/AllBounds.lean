import ZF.EachBound
import ZF.Construction

/-!
# A single internal quantifier over all certificate depths

The set at the finite ordinal n consists of exactly the pair trees of
depth at most n. This gives a uniform internal form of the consistency
goal. A separate specialization theorem checks the meaning at each
external ordinal. Specialization is only used in the forward direction.
-/
namespace ZF.Code.Finite
open Stage
variable {M : Type} (s : Str M)

def SafeAt (n : M) :=
  ∀ X, Value s n X → ∀ u, s.mem u X → ¬ Refutes s u
def Uniform := ∀ n, Num s n → SafeAt s n

variable {s} {n m X Y H : M}

theorem at_zero (h : Models s) (vx : Value s s.zero X) (u : M) :
    s.mem u X ↔ u = o s := by
  obtain ⟨f,hf,fx⟩ := vx
  refine ((levelAt hf (.inl rfl) fx).2 u).trans ⟨?_,Or.inl⟩
  exact fun e => e.resolve_right (fun ⟨i,hi,_⟩ => h.empty i hi)

theorem at_next (h : Models s) (nn : Num s n) (sc : Succ s n m)
    (vx : Value s n X) (vy : Value s m Y) (u : M) : s.mem u Y ↔ Keep s X u := by
  refine ⟨?_,grow h (succNum h nn sc) nn (succMem sc) vy vx⟩
  obtain ⟨f,hf,fy⟩ := vy
  intro hu
  rcases ((levelAt hf (.inl rfl) fy).2 u).mp hu with eq|⟨i,hi,Z,iz,keep⟩
  · obtain ⟨g,hg,gx⟩ := vx
    exact .inl (((levelAt hg (.inl rfl) gx).2 u).mpr (.inl eq))
  · rcases (sc i).mp hi with lt|rfl
    · exact .inl (earlier (restrictHist sc hf)
        ((numGood h nn).2.2.2.2 _ _ vx.choose_spec.1 (restrictHist sc hf) _
          X (.inl rfl) vx.choose_spec.2) lt iz keep)
    · have eq : Z = X := (uniqueValue h nn).unique ⟨f,restrictHist sc hf,iz⟩ vx
      exact eq ▸ keep

theorem bounded (h : Models s) (d : Domain s H) {u : M} (hu : s.mem u H) :
    ∃ n X, Num s n ∧ Value s n X ∧ s.mem u X := by
  obtain ⟨V,hv⟩ := stages h
  have z : s.mem s.zero V := by
    obtain ⟨A,ha,_⟩ := uniqueValue h (numZero s)
    exact (hv _).mpr ⟨s.zero,A,numZero s,ha,(at_zero h ha _).mpr rfl⟩
  have pair (x y : M) (hx : s.mem x V) (hy : s.mem y V) : s.mem (c s x y) V := by
    obtain ⟨n,A,nn,va,xa⟩ := (hv x).mp hx
    obtain ⟨m,B,nm,vb,yb⟩ := (hv y).mp hy
    have next {i C : M} (ni : Num s i) (vc : Value s i C)
        (xc : s.mem x C) (yc : s.mem y C) : s.mem (c s x y) V := by
      obtain ⟨j,sj⟩ := h.adjoin i i
      have nj := succNum h ni sj
      obtain ⟨D,vd,_⟩ := uniqueValue h nj
      exact (hv _).mpr ⟨j,D,nj,vd,(at_next h ni sj vc vd _).mpr (.inr ⟨x,y,xc,yc,rfl⟩)⟩
    rcases comparable h nn nm with (rfl|lt)|lt
    · obtain rfl := (uniqueValue h nn).unique va vb
      exact next nn va xa yb
    · exact next nm vb (grow h nm nn lt vb va (.inl xa)) yb
    · exact next nn va xa (grow h nn nm lt va vb (.inl yb))
  exact (hv u).mp (d.2.2 V z pair u hu)

theorem uniform_iff (h : Models s) : ConNF s ↔ Uniform s := by
  refine (trace_iff h).trans ⟨?_,?_⟩
  · exact fun hn _ _ _ _ u _ ⟨A,d,hu,g⟩ => hn ⟨A,d,u,hu,g⟩
  · rintro safe ⟨A,d,u,hu,g⟩
    obtain ⟨k,X,nk,vx,hx⟩ := bounded h d hu
    exact safe k nk X vx u hx ⟨A,d,hu,g⟩

/-- This relates the internal levels to the earlier finite family, without
claiming that all internal indices are obtained in this way. -/
theorem standard_level (h : Models s) (k : Nat) :
    ∃ n, Num s n ∧ ∀ X, Value s n X → ∀ u, s.mem u X ↔ Depth s k u := by
  induction k with
  | zero => exact ⟨s.zero,numZero s,fun _ hx => at_zero h hx⟩
  | succ k ih =>
    obtain ⟨n,nn,hn⟩ := ih
    obtain ⟨m,sc⟩ := h.adjoin n n
    obtain ⟨X,vx,_⟩ := uniqueValue h nn
    refine ⟨m,succNum h nn sc,?_⟩
    intro Y vy u
    refine (at_next h nn sc vx vy u).trans ⟨?_,?_⟩
    · rintro (e|⟨a,b,ha,hb,eq⟩)
      · exact depth_mono ((hn _ vx _).mp e) (Nat.le_succ _)
      · exact .inr ⟨a,b,eq,(hn _ vx _).mp ha,(hn _ vx _).mp hb⟩
    · rintro (e|⟨a,b,eq,ha,hb⟩)
      · exact .inl ((hn _ vx _).mpr (depth_mono (n := 0) e (Nat.zero_le _)))
      · exact .inr ⟨a,b,(hn _ vx _).mpr ha,(hn _ vx _).mpr hb,eq⟩

theorem specialization (h : Models s) (k : Nat) (v : Nat → M) :
    ∃ n, Num s n ∧ (SafeAt s n ↔ (purify (noShortTrace k)).eval s v) := by
  obtain ⟨n,nn,hn⟩ := standard_level h k
  obtain ⟨X,vx,_⟩ := uniqueValue h nn
  refine ⟨n,nn,?_⟩
  rw [short_pure_correct h]
  exact ⟨fun safe u du => safe _ vx u ((hn X vx u).mpr du),
    fun safe Y vy u hu => safe u ((hn Y vy u).mp hu)⟩

set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

def uniformSentence : Sentence Uniform := by reify_fo
theorem uniform_closed : uniformSentence.form.Closed := by check_fo_closed
def AllBounds := purify uniformSentence.form
theorem all_bounds_sentence : PureForm AllBounds ∧ AllBounds.Closed :=
  ⟨purify_pure _,purify_closed uniform_closed⟩

theorem pure_all_bounds_equivalence : Proves PureZFC (SetAx.bic NFConsistency AllBounds) := by
  apply (pure_iff (SetAx.bic conSentence.form uniformSentence.form)).mpr
  apply complete
  intro X _ r h v
  exact (SetAx.evBic _ _).mpr ((conSentence.correct r v).trans
    ((uniform_iff h).trans (uniformSentence.correct r v).symm))

theorem goal_iff_all_bounds : Goal ↔ Proves PureZFC AllBounds := by
  constructor
  · intro d
    apply complete
    intro X _ r h v
    exact ((SetAx.evBic _ _).mp (sound pure_all_bounds_equivalence X r h v)).mp
      (sound d X r h v)
  · intro d
    apply complete
    intro X _ r h v
    exact ((SetAx.evBic _ _).mp (sound pure_all_bounds_equivalence X r h v)).mpr
      (sound d X r h v)

end ZF.Code.Finite
