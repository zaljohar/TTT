import ZF.RamseyBase

/-!
# Taking one coordinate of ultrafilter limits

The truth value for each test is decided by the ultrafilter. An internal
finite intersection of the resulting large sets makes all decisions
simultaneously correct.
-/
namespace ZF.Ramsey
open Stage Ultra TreeRec
variable {M : Type} {s : Str M} {N U n m F C D t k v u l w : M}

theorem limit_exists (h : Models s) (N U n F C : M) :
    ∃ D, Limit s N U n F C D := by
  obtain ⟨B,hB⟩ := pairBox h n N
  obtain ⟨P,hP⟩ := h.power B
  obtain ⟨A,hA⟩ := pairBox h P F
  obtain ⟨D,hd⟩ : ∃ D, ∀ z, s.mem z D ↔ s.mem z A ∧
      ∃ t p, z = s.pair t p ∧ Majority s N U n t C p := by separate_fo h
  refine ⟨D,fun t p ht hp => ⟨?_,?_⟩⟩
  · intro e
    obtain ⟨_,t',p',eq,hm⟩ := (hd _).mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact hm
  · intro hm
    have st : s.mem t P := by
      apply (hP _).mpr
      intro z hz
      obtain ⟨i,x,hi,hx,rfl⟩ := ht.1 _ hz
      exact hB _ _ hi hx
    exact (hd _).mpr ⟨hA _ _ st hp,t,p,rfl,hm⟩

theorem test (h : Models s) (hu : IsUltra s N U) (ld : Limit s N U n F C D)
    (ht : Tuple s N n t) {p : M} (hp : s.mem p F) :
    ∃ A, s.mem A U ∧ ∀ k, s.mem k A → (Graph s D t p ↔ Bit s n t C k p) := by
  obtain ⟨B,hB⟩ : ∃ B, ∀ k, s.mem k B ↔ s.mem k N ∧ Bit s n t C k p := by separate_fo h
  have eq : Graph s D t p ↔ s.mem B U := by
    refine (ld t p ht hp).trans ⟨?_,fun hb => ⟨B,hb,hB⟩⟩
    rintro ⟨A,ha,hA⟩
    have e : A = B := h.ext (fun k => (hA k).trans (hB k).symm)
    exact e ▸ ha
  have sub : Sub s B N := fun _ e => ((hB _).mp e).1
  rcases hu.2 _ sub with hb|⟨A,ha,hA⟩
  · exact ⟨B,hb,fun _ e => ⟨fun _ => ((hB _).mp e).2,fun _ => eq.mpr hb⟩⟩
  · have hn := (IsUltra.complement hu sub hA).mp ha
    refine ⟨A,ha,fun k e => ⟨fun d => (hn (eq.mp d)).elim,?_⟩⟩
    obtain ⟨hk,nk⟩ := (hA _).mp e
    exact fun b => (nk ((hB _).mpr ⟨hk,b⟩)).elim

theorem approx (h : Models s) (hu : IsUltra s N U) (hf : Finite s F)
    (ld : Limit s N U n F C D) (ht : Tuple s N n t) : Approx s U n F C D t := by
  obtain ⟨P,hP⟩ := h.power F
  obtain ⟨I,hI⟩ : ∃ I, ∀ X, s.mem X I ↔ s.mem X P ∧
      Approx s U n X C D t := by separate_fo h
  apply ((hI _).mp (hf I ?_ ?_)).2
  · refine (hI _).mpr ⟨(hP _).mpr (fun x hx => (h.empty x hx).elim),
      N,hu.1.1,fun _ p _ hp => (h.empty p hp).elim⟩
  · intro X p Y hi sx hp hy
    obtain ⟨_,A,ha,hA⟩ := (hI _).mp hi
    obtain ⟨B,hb,hB⟩ := test h hu ld ht hp
    obtain ⟨K,hk,ka,kb⟩ := hu.1.2.2.2.2 _ _ ha hb
    refine (hI _).mpr ⟨(hP _).mpr ?_,K,hk,?_⟩
    · intro q hq
      exact ((hy _).mp hq).elim (sx _) (fun e => e.symm ▸ hp)
    · intro k q ek eq
      rcases (hy q).mp eq with hq|rfl
      · exact hA k q (ka k ek) hq
      · exact hB k (kb k ek)

theorem Approx.agree {A : M} (h : Models s)
    (a : ∀ k p, s.mem k A → s.mem p F → (Graph s D t p ↔ Bit s n t C k p))
    (hk : s.mem k A) (e : Append s n t k v) (p) (hp : s.mem p F) :
    Graph s D t p ↔ Graph s C v p := by
  refine (a k p hk hp).trans ⟨?_,fun b => ⟨v,e,b⟩⟩
  rintro ⟨w,ew,g⟩
  obtain rfl := h.ext (fun z => (ew z).trans (e z).symm)
  exact g

end ZF.Ramsey
