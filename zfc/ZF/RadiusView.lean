import ZF.RadiusLevel
import ZF.RestoreProfile

/-! A retained label sees precisely its earlier rays on the preceding
ball. Two lists with the same suffix have the same final ball, even
when the ranks carrying it are different. -/
namespace ZF.Ray
open Stage Restore
variable {M : Type} {s : Str M}
  {N L C D J W E I I' P Q A n m x i k l X Y H K U V : M}

theorem countMono (h : Models s) (cp : Counts s I P) (na : Num s A) (nn : Num s n)
    (pa : Graph s P A m) (pn : Graph s P n k) (le : Up s n A) : Up s k m := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ i, s.mem i Z ↔ s.mem i N ∧
      ∀ u, Graph s P i u → Up s i A → Up s u m := by separate_fo h
  suffices s.mem n Z from ((hZ _).mp this).2 k pn le
  apply nn
  refine ⟨(hZ _).mpr ⟨(hN _).mpr (numZero s),?_⟩,?_⟩
  · intro u pu le'
    rcases le' with rfl|e
    · obtain ⟨v,hv⟩ := cp.2.1 _ (numZero s)
      exact .inl (((hv _).mp pa).trans ((hv _).mp pu).symm)
    · exact (h.empty _ e).elim
  intro i hi
  obtain ⟨im,ih⟩ := (hZ _).mp hi
  have ni := (hN _).mp im
  obtain ⟨j,sj⟩ := h.adjoin i i
  refine ⟨j,(hZ _).mpr ⟨(hN _).mpr (succNum h ni sj),?_⟩,sj⟩
  intro u pu le'
  rcases le' with e|e
  · subst A
    obtain ⟨v,hv⟩ := cp.2.1 j na
    exact .inl (((hv _).mp pa).trans ((hv _).mp pu).symm)
  obtain ⟨v,hv⟩ := cp.2.1 _ ni
  have pv := (hv _).mpr rfl
  have mv := ih v pv ((sj _).mp e).symm
  rcases count_step h cp ni sj pv pu with ⟨_,su⟩|⟨_,rfl⟩
  · exact .inr (promote su mv)
  · exact mv

theorem visible (h : Models s) (b : Built s N L C D J W E) (cp : Counts s I P)
    (reg : Tower.Region s W P X) (a : Balls s W X H) (na : Num s A) (ha : s.mem A I)
    (pa : Graph s P A m) (sn : Succ s n m) (hu : Graph s H n U)
    (hx : s.mem x W) (px : Position s x i s.zero) : s.mem x U ↔ s.mem i A := by
  have nm := count_num h cp na pa
  have nn := numLt h nm (succMem sn)
  have ni := (px.num h b hx).1
  obtain ⟨v,hv⟩ := cp.2.1 _ ni
  have pv := (hv _).mpr rfl
  rw [ballLevel h b (profile h b.omega cp) reg a nn hu hx px pv (plusLeftZero h nn)]
  constructor
  · intro le
    rcases comparable h na ni with ai|ia
    · have mv := countMono h cp na ni pa pv ai
      exact (h.mem_irrefl _ (strip (numGood h (count_num h cp ni pv)).1 mv (promote sn le))).elim
    · exact ia
  · intro ia
    rcases splitNum h na with e|⟨u,nu,su⟩
    · exact (h.empty _ (e ▸ ia)).elim
    obtain ⟨z,hz⟩ := cp.2.1 _ nu
    have pz := (hz _).mpr rfl
    have sz := ((count_step h cp nu su pz pa).resolve_right (fun e => e.1 ha)).2
    have ze := succInj h sz sn
    subst z
    exact countMono h cp ni nu pv pz ((su _).mp ia).symm

theorem countSuffix (h : Models s) (cp : Counts s I P) (cq : Counts s I' Q)
    (na : Num s A) (pn : Graph s P A k) (qn : Graph s Q A l)
    (same : ∀ t, Num s t → s.mem A t → (s.mem t I ↔ s.mem t I'))
    (nn : Num s n) (en : Up s n A) {r t : M} (pr : Graph s P n r) (qt : Graph s Q n t) :
    ∃ d, Num s d ∧ Plus s d k r ∧ Plus s d l t := by
  have start {u v} (pu : Graph s P A u) (qv : Graph s Q A v) :
      ∃ d, Num s d ∧ Plus s d k u ∧ Plus s d l v := by
    obtain ⟨_,hp⟩ := cp.2.1 _ na
    obtain ⟨_,hq⟩ := cq.2.1 _ na
    have eu := ((hp _).mp pu).trans ((hp _).mp pn).symm
    have ev := ((hq _).mp qv).trans ((hq _).mp qn).symm
    exact ⟨s.zero,numZero s,eu.symm ▸ plusLeftZero h (count_num h cp na pn),
      ev.symm ▸ plusLeftZero h (count_num h cq na qn)⟩
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ i, s.mem i Z ↔ s.mem i N ∧
      ∀ u v, Up s i A → Graph s P i u → Graph s Q i v →
        ∃ d, Num s d ∧ Plus s d k u ∧ Plus s d l v := by separate_fo h
  suffices s.mem n Z from ((hZ _).mp this).2 r t en pr qt
  apply nn
  refine ⟨(hZ _).mpr ⟨(hN _).mpr (numZero s),?_⟩,?_⟩
  · intro u v e pu qv
    rcases e with rfl|e
    · exact start pu qv
    · exact (h.empty _ e).elim
  intro i hi
  obtain ⟨im,ih⟩ := (hZ _).mp hi
  have ni := (hN _).mp im
  obtain ⟨j,sj⟩ := h.adjoin i i
  refine ⟨j,(hZ _).mpr ⟨(hN _).mpr (succNum h ni sj),?_⟩,sj⟩
  intro u v e pu qv
  rcases e with e|e
  · subst A
    exact start pu qv
  obtain ⟨r',hr⟩ := cp.2.1 _ ni
  obtain ⟨t',ht⟩ := cq.2.1 _ ni
  have pr' := (hr _).mpr rfl
  have qt' := (ht _).mpr rfl
  obtain ⟨d,nd,dr,dt⟩ := ih _ _ ((sj _).mp e).symm pr' qt'
  have ss := same _ (succNum h ni sj) e
  have cs := count_step h cq ni sj qt' qv
  rcases count_step h cp ni sj pr' pu with ⟨ji,su⟩|⟨ji,rfl⟩
  · have sv := (cs.resolve_right (fun e => e.1 (ss.mp ji))).2
    obtain ⟨d',sd⟩ := h.adjoin d d
    exact ⟨d',succNum h nd sd,dr.leftSucc h (count_num h cp na pn) sd su,
      dt.leftSucc h (count_num h cq na qn) sd sv⟩
  · obtain rfl := (cs.resolve_left (fun e => ji (ss.mpr e.1))).2
    exact ⟨d,nd,dr,dt⟩

theorem equalBalls (h : Models s) (b : Built s N L C D J W E)
    (cp : Counts s I P) (cq : Counts s I' Q)
    (reg : Tower.Region s W P X) (reg' : Tower.Region s W Q Y)
    (a : Balls s W X H) (c : Balls s W Y K)
    (na : Num s A) (pa : Graph s P A n) (qa : Graph s Q A m)
    (same : ∀ t, Num s t → s.mem A t → (s.mem t I ↔ s.mem t I'))
    (hu : Graph s H n U) (hv : Graph s K m V) : U = V := by
  have nn := count_num h cp na pa
  have nm := count_num h cq na qa
  apply h.ext
  intro x
  by_cases hx : s.mem x W
  · obtain ⟨r,k,nr,nk,px⟩ := b.position hx
    obtain ⟨u,hu'⟩ := cp.2.1 _ nr
    obtain ⟨v,hv'⟩ := cq.2.1 _ nr
    have pu := (hu' _).mpr rfl
    have qv := (hv' _).mpr rfl
    obtain ⟨t,nt,kt,_⟩ := plusFacts h nk nn
    obtain ⟨w,nw,kw,_⟩ := plusFacts h nk nm
    rw [ballLevel h b (profile h b.omega cp) reg a nn hu hx px pu kt,
        ballLevel h b (profile h b.omega cq) reg' c nm hv hx px qv kw]
    rcases comparable h na nr with ar|ra
    · obtain ⟨_,_,du,dv⟩ := countSuffix h cp cq na pa qa same nr ar pu qv
      exact (du.ord h nk nn kt).trans (dv.ord h nk nm kw).symm
    · exact iff_of_true
        (leTrans h nt (countMono h cp nr na pu pa (.inr ra))
          (((plusLeftZero h nn).ord h nk nn kt).mpr (numGood h nk).2.1))
        (leTrans h nw (countMono h cq nr na qv qa (.inr ra))
          (((plusLeftZero h nm).ord h nk nm kw).mpr (numGood h nk).2.1))
  · exact iff_of_false (fun e => hx ((a.tail h b (regionTail h reg) nn hu).1 _ e))
      (fun e => hx ((c.tail h b (regionTail h reg') nm hv).1 _ e))

theorem visibleColour (h : Models s) (b : Built s N L C D J W E) (cp : Counts s I P)
    (reg : Tower.Region s W P X) (a : Balls s W X H) (na : Num s A) (ha : s.mem A I)
    (pa : Graph s P A m) (sn : Succ s n m) (hu : Graph s H n U) :
    ∀ x c i, s.mem x U → Col s x c → At s c i s.zero →
      i ≠ s.zero → ¬ Succ s s.zero i → s.mem i A := by
  intro x c i hx hc ca _ _
  have nn := numLt h (count_num h cp na pa) (succMem sn)
  exact (visible h b cp reg a na ha pa sn hu
    ((a.tail h b (regionTail h reg) nn hu).1 _ hx) ⟨c,hc,ca⟩).mp hx

theorem visibleBase (h : Models s) (b : Built s N L C D J W E) (cp : Counts s I P)
    (reg : Tower.Region s W P X) (one : ∀ t, Succ s s.zero t → s.mem t I) (a : M) :
    ∀ x c i, s.mem x X → Col s x c → At s c i s.zero →
      i ≠ s.zero → ¬ Succ s s.zero i → s.mem i a := by
  intro x c i hx hc ca ne ns
  obtain ⟨t,st⟩ := h.adjoin s.zero s.zero
  obtain ⟨H,ball⟩ := balls h W X
  have tt := (cp.2.2.2 _ _ _ _ (numZero s) st ((cp.2.2.1 _).mpr rfl)).mpr
    ⟨t,st,.inl ⟨one t st,st⟩⟩
  have hi := visibleColour h b cp reg ball (succNum h (numZero s) st)
    (one t st) tt st ((ball.2.2.1 _).mpr rfl) x c i hx hc ca ne ns
  exact ((st i).mp hi).elim (fun e => (h.empty _ e).elim) (fun e => (ne e).elim)

end ZF.Ray
