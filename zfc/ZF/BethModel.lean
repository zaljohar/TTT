import ZF.BethBase
import ZF.Reduction
import ZF.Ultra

/-!
# Size control for the erased model and its complete satisfaction data

Only the syntax universe and the common carrier need to belong to the
block. Relations used to transfer the typed hypotheses are restricted to
their stated domains when forming the output. Each assignment is a set
of pairs, so a single extra power set bounds the family of assignments.
-/
namespace ZF.Beth
open TreeRec Code
variable {M : Type} (s : Str M)

def modelTuple (H b u r a t l : M) :=
  s.pair H (s.pair b (s.pair u (s.pair r (s.pair a (s.pair t l)))))

def BoundedModel (B H b u : M) : Prop :=
  ∃ r a t l, s.mem (modelTuple s H b u r a t l) B ∧
    Syntax s (store s b) H ∧ Assignments s (store s b) (tables s u r a t l) ∧
    Truth s (store s b) (tables s u r a t l) ∧
    NFconditions (store s b) (tables s u r a t l)

variable {s} {B H b u E f X Y a r t l : M}

theorem BoundedModel.internal (hm : BoundedModel s B H b u) : InternalModel s := by
  obtain ⟨r,a,t,l,_,model⟩ := hm
  exact ⟨H,b,u,r,a,t,l,model⟩

theorem BoundedModel.consistency (hm : BoundedModel s B H b u) (h : Models s) : ConNF s :=
  model_consistency h hm.internal

theorem BoundedModel.noTrace (hm : BoundedModel s B H b u) (h : Models s) : Finite.NoTrace s :=
  (Finite.trace_iff h).mp (hm.consistency h)

theorem Closed.modelParts (cl : Closed s B) (h : Models s)
    (hm : s.mem (modelTuple s H b u r a t l) B) :
    s.mem H B ∧ s.mem b B ∧ s.mem u B ∧ s.mem r B ∧
    s.mem a B ∧ s.mem t B ∧ s.mem l B := by
  have hb := cl.snd h hm
  have hu := cl.snd h hb
  have hr := cl.snd h hu
  have ha := cl.snd h hr
  have ht := cl.snd h ha
  exact ⟨cl.fst h hm,cl.fst h hb,cl.fst h hu,cl.fst h hr,cl.fst h ha,cl.fst h ht,cl.snd h ht⟩

theorem Closed.restrictPairs (cl : Closed s B) (h : Models s)
    (xs : s.mem X B) (ys : s.mem Y B) (R : M) :
    ∃ S, s.mem S B ∧ ∀ x y, s.mem x X → s.mem y Y →
      (s.mem (c s x y) S ↔ s.mem (c s x y) R) := by
  obtain ⟨D,ds,box⟩ := cl.box h xs ys
  obtain ⟨S,hS⟩ : ∃ S, ∀ z, s.mem z S ↔ s.mem z D ∧ s.mem z R ∧
      ∃ x y, z = s.pair x y ∧ s.mem x X ∧ s.mem y Y := by separate_fo h
  refine ⟨S,cl.sub ds (fun _ hz => ((hS _).mp hz).1),?_⟩
  intro x y hx hy
  exact (hS _).trans ⟨fun a => a.2.1,fun e => ⟨box x y hx hy,e,x,y,rfl,hx,hy⟩⟩

theorem Closed.assignments (cl : Closed s B) (h : Models s)
    (hs : s.mem H B) (us : s.mem u B) (sy : Syntax s (store s b) H)
    (full : FullAssignments s b u a) : s.mem a B := by
  obtain ⟨D,ds,box⟩ := cl.box h hs us
  obtain ⟨P,ps,hp⟩ := cl.power ds
  apply cl.sub ps
  intro v hv
  apply (hp _).mpr
  intro z hz
  obtain ⟨i,x,ni,hx,rfl⟩ := ((full _).mp hv).1 _ hz
  exact box _ _ (sy.2.2.2.2.1 _ ni) hx

theorem Closed.truth (cl : Closed s B) (h : Models s)
    (hs : s.mem H B) (as' : s.mem a B) (good : Good s H) (sy : Syntax s (store s b) H)
    (full : FullAssignments s b u a) (inh : Ultra.Inh s u) (r : M) :
    ∃ t l, s.mem t B ∧ s.mem l B ∧ Truth s (store s b) (tables s u r a t l) := by
  obtain ⟨D,pow⟩ : ∃ D, TruthBuild.Pwr s a D := h.power a
  obtain ⟨G,sol⟩ := TruthBuild.solve h good pow b u r
  obtain ⟨t₀,ft₀⟩ := TruthBuild.flatten h a H D G
  obtain ⟨t,ts,ft⟩ := cl.restrictPairs h as' hs t₀
  obtain ⟨K,ctx⟩ := TruthBuild.solveList h good pow t
  obtain ⟨l₀,fl₀⟩ := TruthBuild.flatten h a H D K
  obtain ⟨l,ls,fl⟩ := cl.restrictPairs h as' hs l₀
  exact ⟨t,l,ts,ls,TruthBuild.tabulate h sy (full_assign h sy full inh) sol
    (fun v p hv hp => (ft _ _ hv hp).trans (ft₀ v p hv hp)) ctx
    (fun v g hv hg => (fl _ _ hv hg).trans (fl₀ v g hv hg))⟩

theorem Closed.iteration (cl : Closed s B) (h : Models s)
    (us : s.mem u B) (sy : Syntax s (store s b) H)
    (perm : Iter.Permutation s u f) (law : Iter.ShiftLaw s b u E f) :
    ∃ F r, s.mem r B ∧ ∀ a t l L T,
      Shift.Powers s (store s b) (tables s u r a t l) (Shift.read s E F L T) ∧
      Shift.Links s (store s b) (tables s u r a t l) (Shift.read s E F L T) := by
  obtain ⟨F,r₀,iter⟩ := Iter.build h sy perm law
  obtain ⟨r,rs,eq⟩ := cl.restrictPairs h us us r₀
  refine ⟨F,r,rs,?_⟩
  intro a t l L T
  obtain ⟨pw,step,erase⟩ := iter a t l L T
  exact ⟨pw,step,fun x y z hx hy hz p => (eq x y hx hy).trans (erase x y z hx hy hz p)⟩

theorem smallModel (h : Models s) (cl : Closed s B) {H b u E f : M}
    (hs : s.mem H B) (us : s.mem u B) (good : Good s H) (hb : Canonical s H b)
    (inh : Ultra.Inh s u) (perm : Iter.Permutation s u f) (law : Iter.ShiftLaw s b u E f)
    (req : TypedRequirement s H b u E) : BoundedModel s B H b u := by
  obtain ⟨sy,ni,si,_⟩ := canonicalFacts h good hb
  have bs := cl.sub hs (Y := b) (fun z hz => ((hb z).mp hz).1)
  obtain ⟨F,r,rs,iter⟩ := cl.iteration h us sy perm law
  obtain ⟨a,L,T,full,lab,ev⟩ := arbitraryTypedEvaluation h H b u E good hb
  have as' := cl.assignments h hs us sy full
  obtain ⟨t,l,ts,ls,tr⟩ := cl.truth h hs as' good sy full inh r
  have th := req _ _ _ full lab ev
  obtain ⟨pw,lk⟩ := iter a t l L T
  have va := full_assign (r := r) (t := t) (l := l) h sy full inh
  have lift := full_liftable h sy full ni pw lk
  have allK := Shift.powers_all h sy ni pw lk
  have allP := Shift.good_all (t := Shift.read s E F L T) sy va tr ev allK si (Shift.separate_good h H b u r a t l E F L T)
  have nf := Shift.erase sy va lk allK lift th allP
  exact ⟨r,a,t,l,cl.pair hs (cl.pair bs (cl.pair us (cl.pair rs
    (cl.pair as' (cl.pair ts ls))))),sy,va,tr,nf⟩

end ZF.Beth
