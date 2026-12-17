import ZF.SupportInduction
import ZF.Construction

/-!
# Supported windows imply typed comprehension

This is a first-order derivation for the model's own formula codes and
assignments. The links are fixed before considering a window or a formula.
Only set-indexed permutations of the common carrier are used.
-/
namespace ZF.Code.Support
variable {M : Type} {s : Str M} {H b u a E m k i q L T v w w' x : M}

lemma upd_unique (h : Models s) (full : FullAssignments s b u a)
    (upd : Upd (store s b) (tables s u s.zero a s.zero s.zero) v i x w)
    (upd' : Upd (store s b) (tables s u s.zero a s.zero s.zero) v i x w') :
    w = w' := by
  have left := (full w).mp upd.1
  have right := (full w').mp upd'.1
  have eq (j y) (hj : (store s b).num j) : Get s w j y ↔ Get s w' j y := by
    by_cases ji : j = i
    · subst j
      constructor
      · intro hy
        obtain rfl := left.2.2 _ _ _ hj hy upd.2.1
        exact upd'.2.1
      · intro hy
        obtain rfl := right.2.2 _ _ _ hj hy upd'.2.1
        exact upd.2.1
    · exact (upd.2.2 j y hj ji).trans (upd'.2.2 j y hj ji).symm
  apply h.ext
  intro p
  constructor
  · intro hp
    obtain ⟨j,y,hj,_,rfl⟩ := left.1 _ hp
    exact (eq j y hj).mp hp
  · intro hp
    obtain ⟨j,y,hj,_,rfl⟩ := right.1 _ hp
    exact (eq j y hj).mpr hp

theorem typed (h : Models s) (sy : Syntax s (store s b) H)
    (full : FullAssignments s b u a) (hl : ExactLab s b H L)
    (ev : TypedTruth s b u a E L T) (win : Windows s b u E) :
    TypedConditions s b u a E L T := by
  obtain ⟨I,cover,windows⟩ := win
  constructor
  · obtain ⟨K,hK,hk⟩ := cover.1 _ (Shift.nz sy)
    obtain ⟨G,S,A,frame⟩ := windows K hK
    exact (frame.2 _ (Shift.nz sy) hk).2.2.2.1
  · intro v m p q i k hv lab hi
    obtain ⟨J,hJ,loc⟩ := local_all h sy full hl ev cover m p q lab
    obtain ⟨_,ni,nk⟩ := Shift.app sy hi
    obtain ⟨K,hK,hk⟩ := cover.1 k nk
    obtain ⟨W,hW,sj,sk⟩ := cover.2 J K hJ hK
    obtain ⟨G,S,A,frame⟩ := windows W hW
    obtain ⟨F,hF,pf⟩ := loc _ _ _ _ hW sj frame v hv
    obtain ⟨X,hX⟩ : ∃ X, ∀ x, s.mem x X ↔ s.mem x u ∧
        ∃ w, Upd (store s b) (tables s u s.zero a s.zero s.zero) v i x w ∧ Sat s T m w q := by
      separate_fo h
    have satMatch {x w} (hx : s.mem x u)
        (hw : Upd (store s b) (tables s u s.zero a s.zero s.zero) v i x w) :
        s.mem x X ↔ Sat s T m w q := by
      refine (hX x).trans ⟨?_,fun hs => ⟨hx,w,hw,hs⟩⟩
      rintro ⟨_,w',hw',hs⟩
      obtain rfl := upd_unique h full hw hw'
      exact hs
    have invariant : ∀ g x y, s.mem g F → s.mem x u → s.mem y u →
        Act s A g k x y → (s.mem x X ↔ s.mem y X) := by
      intro g x y hg hx hy act
      obtain ⟨w,hw⟩ := full.updateVal (r := s.zero) (t := s.zero) (l := s.zero) h sy ni hv hx
      obtain ⟨w',hw'⟩ := full.updateVal (r := s.zero) (t := s.zero) (l := s.zero) h sy ni hv hy
      have near := near_update sy full hv hi act hw hw'
      exact (satMatch hx hw).trans ((pf g w w' hg hw.1 hw'.1 near).trans (satMatch hy hw').symm)
    obtain ⟨z,hz,rep⟩ := (frame.2 k nk (sk k hk)).2.2.2.2 X F
      (fun x hx => ((hX x).mp hx).1) hF invariant
    exact ⟨z,hz,fun x w hx hw => (rep x hx).trans (satMatch hx hw)⟩

theorem requirement (h : Models s) (sy : Syntax s (store s b) H)
    (win : Windows s b u E) : TypedRequirement s H b u E :=
  fun _ _ _ full hl ev => typed h sy full hl ev win

def Scheme (s : Str M) : Prop :=
  ∀ H b u E, Syntax s (store s b) H → Windows s b u E → TypedRequirement s H b u E

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
def supportSentence : Sentence Scheme := by reify_fo
theorem support_closed : supportSentence.form.Closed := by check_fo_closed

theorem pure_supported_comprehension : Proves PureZFC (purify supportSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro N _ r hr val
  exact (supportSentence.correct r val).mpr (fun _ _ _ _ sy => requirement hr sy)

end ZF.Code.Support
