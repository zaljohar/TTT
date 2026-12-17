import ZF.RestorePath
import ZF.RadiusView
import ZF.RadiusSigma

/-! Displacements count omitted labels, using the same internal recursion
as for positions. Disjoint unions give the composition law. -/
namespace ZF.Restore
open Stage Tower
variable {M : Type} (s : Str M)

def Part (I J K : M) := ∀ t, Num s t →
    (s.mem t I → ¬ s.mem t J) ∧ (s.mem t K ↔ s.mem t I ∨ s.mem t J)

def Missing (N I J : M) := ∀ t, s.mem t J ↔ s.mem t N ∧ ¬ s.mem t I

def Distance (N I P : M) := ∃ J, Missing s N I J ∧ Counts s J P

def Canon (N W σ I p : M) := ∃ P, Distance s N I P ∧ Ray.Slide s W σ P p

variable {s} {N I J K D P Q R U V T W σ i j n a b x y z p : M}

lemma sumCount (h : Models s) (part : Part s I J K) (cp : Counts s I P)
    (cq : Counts s J Q) (cr : Counts s K R) (ni : Num s i)
    (px : Graph s P i x) (qy : Graph s Q i y) (rz : Graph s R i z) : Ray.Plus s x y z := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨Z,hZ⟩ : ∃ Z, ∀ i, s.mem i Z ↔ s.mem i N ∧
    ∀ x y z, Graph s P i x → Graph s Q i y → Graph s R i z → Ray.Plus s x y z := by
    separate_fo h
  suffices hz : s.mem i Z from ((hZ _).mp hz).2 _ _ _ px qy rz
  apply ni
  refine ⟨(hZ _).mpr ⟨(hN _).mpr (numZero s),?_⟩,?_⟩
  · intro x y z gx gy gz
    obtain rfl := (cp.2.2.1 _).mp gx
    obtain rfl := (cq.2.2.1 _).mp gy
    obtain rfl := (cr.2.2.1 _).mp gz
    exact Ray.plusZero h _
  intro i hi
  obtain ⟨im,ih⟩ := (hZ _).mp hi
  have ni := (hN _).mp im
  obtain ⟨j,sj⟩ := h.adjoin i i
  have nj := succNum h ni sj
  refine ⟨j,(hZ _).mpr ⟨(hN _).mpr nj,?_⟩,sj⟩
  intro u v w pu qv rw'
  obtain ⟨x,hx⟩ := cp.2.1 _ ni
  obtain ⟨y,hy⟩ := cq.2.1 _ ni
  obtain ⟨z,hz⟩ := cr.2.1 _ ni
  have gx := (hx _).mpr rfl
  have gy := (hy _).mpr rfl
  have gz := (hz _).mpr rfl
  have ny := count_num h cq ni gy
  have plus := ih _ _ _ gx gy gz
  have q := count_step h cq ni sj gy qv
  have r := count_step h cr ni sj gz rw'
  obtain ⟨disj,un⟩ := part _ nj
  rcases count_step h cp ni sj gx pu with ⟨ji,su⟩|⟨ji,rfl⟩
  · obtain rfl := (q.resolve_left (fun e => disj ji e.1)).2
    have sw := (r.resolve_right (fun e => e.1 (un.mpr (.inl ji)))).2
    exact plus.leftSucc h ny su sw
  rcases q with ⟨jj,sv⟩|⟨jj,rfl⟩
  · exact plus.raise ny sv (r.resolve_right (fun e => e.1 (un.mpr (.inr jj)))).2
  obtain rfl := (r.resolve_left (fun e => (un.mp e.1).elim ji jj)).2
  exact plus

lemma missing (h : Models s) (N I : M) : ∃ J, Missing s N I J := by
  unfold Missing
  separate_fo h

lemma distance (h : Models s) (N I : M) : ∃ P, Distance s N I P := by
  obtain ⟨J,mj⟩ := missing h N I
  obtain ⟨P,cp⟩ := counts h J
  exact ⟨P,J,mj,cp⟩

lemma Distance.profile (d : Distance s N I P) (h : Models s) (om : Omega s N) :
    Tower.Profile s N P := by
  obtain ⟨_,_,cp⟩ := d
  exact Restore.profile h om cp

lemma Distance.positive (d : Distance s N I P) (h : Models s) (fi : Full s N I a)
    (na : Num s a) (ni : Num s i) (gx : Graph s P i x) (pos : x ≠ s.zero) :
    s.mem a i := by
  obtain ⟨J,mj,cp⟩ := d
  rcases comparable h ni na with le|lt
  · exfalso
    apply pos
    obtain ⟨T,hT⟩ := numbers h
    obtain ⟨Z,hZ⟩ : ∃ Z, ∀ j, s.mem j Z ↔ s.mem j T ∧
      (Up s a j → Graph s P j s.zero) := by separate_fo h
    suffices hz : s.mem i Z by
      obtain ⟨t,ht⟩ := cp.2.1 _ ni
      exact ((ht _).mp gx).trans ((ht _).mp (((hZ _).mp hz).2 le)).symm
    apply ni
    refine ⟨(hZ _).mpr ⟨(hT _).mpr (numZero s),fun _ => (cp.2.2.1 _).mpr rfl⟩,?_⟩
    intro j hj
    obtain ⟨jm,ih⟩ := (hZ _).mp hj
    have nj := (hT _).mp jm
    obtain ⟨k,sk⟩ := h.adjoin j j
    refine ⟨k,(hZ _).mpr ⟨(hT _).mpr (succNum h nj sk),?_⟩,sk⟩
    intro ka
    have jz := ih (.inr (strip (numGood h na).1 ka (succMem sk)))
    exact (cp.2.2.2 _ _ _ _ nj sk jz).mpr
      ⟨k,sk,.inr ⟨fun e => ((mj _).mp e).2 (fi.2.1 _ ka),rfl⟩⟩
  · exact lt

lemma toAll (h : Models s) (om : Omega s N) (fi : Full s N I a) (na : Num s a)
    (cp : Counts s I P) (dq : Distance s N I Q) (cr : Counts s N R) (ni : Num s i)
    (px : Graph s P i x) (qy : Graph s Q i y) (rz : Graph s R i z) :
    Ray.Plus s x y z ∧ (y ≠ s.zero → Up s x a) := by
  refine ⟨?_,fun e => Ray.countMono h cp na ni (countFull h cp fi na) px
    (.inr (dq.positive h fi na ni qy e))⟩
  obtain ⟨J,mj,cq⟩ := dq
  apply sumCount h _ cp cq cr ni px qy rz
  intro t nt
  refine ⟨fun ti tj => ((mj _).mp tj).2 ti,fun tn => ?_,fun _ => (om _).mpr nt⟩
  by_cases ti : s.mem t I
  · exact .inl ti
  · exact .inr ((mj _).mpr ⟨tn,ti⟩)

lemma toCut (h : Models s) (fi : Full s N J b) (ok : Usable s a b)
    (sn : Succ s a n) (ci : Cut s J a b I) (cd : Cut s N a b D)
    (cp : Counts s I P) (dq : Distance s N J Q) (cr : Counts s D R) (ni : Num s i)
    (px : Graph s P i x) (qy : Graph s Q i y) (rz : Graph s R i z) :
    Ray.Plus s x y z ∧ (y ≠ s.zero → Up s x n) := by
  refine ⟨?_,fun e => Ray.countMono h cp ok.2.1 ni (countCut h cp fi ci ok sn) px
    (.inr (dq.positive h fi ok.2.1 ni qy e))⟩
  obtain ⟨T,mt,cq⟩ := dq
  apply sumCount h _ cp cq cr ni px qy rz
  intro t _
  rw [ci,cd,mt]
  have sub := fi.1 t
  have inJ : s.mem t b → s.mem t J := fun e => fi.2.1 _ (.inr e)
  refine ⟨fun e z => z.2 e.1,?_,?_⟩
  · rintro ⟨tn,notgap⟩
    by_cases tj : s.mem t J
    · exact .inl ⟨tj,notgap⟩
    · exact .inr ⟨tn,tj⟩
  · rintro (⟨tj,no⟩|⟨tn,no⟩)
    · exact ⟨sub tj,no⟩
    · exact ⟨tn,fun e => no (inJ e.2)⟩

lemma sumDisplacements (h : Models s) (om : Omega s N) (fj : Full s N J b)
    (ci : Cut s J a b I) (cd : Cut s N a b D)
    (dp : Distance s N J P) (dq : Distance s N D Q) (dr : Distance s N I R)
    (ni : Num s i) (px : Graph s P i x) (qy : Graph s Q i y) (rz : Graph s R i z) :
    Ray.Plus s x y z := by
  obtain ⟨_,mp,cp⟩ := dp
  obtain ⟨_,mq,cq⟩ := dq
  obtain ⟨_,mr,cr⟩ := dr
  apply sumCount h _ cp cq cr ni px qy rz
  intro t nt
  rw [mp,mq,mr,ci,cd]
  have tn := (om _).mpr nt
  have inJ : s.mem t b → s.mem t J := fun e => fj.2.1 _ (.inr e)
  refine ⟨fun e z => z.2 ⟨tn,fun g => e.2 (inJ g.2)⟩,?_,?_⟩
  · intro e
    by_cases tj : s.mem t J
    · exact .inr ⟨tn,fun u => e.2 ⟨tj,u.2⟩⟩
    · exact .inl ⟨tn,tj⟩
  · rintro (e|e)
    · exact ⟨tn,fun u => e.2 u.1⟩
    · exact ⟨tn,fun u => e.2 ⟨tn,u.2⟩⟩

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem marks (h : Models s) (_om : Omega s N) (W σ : M) :
    ∃ V, ∀ I a p, Full s N I a → (Mark s V I a p ↔ Canon s N W σ I p) := by
  obtain ⟨P,hP⟩ := h.power N
  obtain ⟨Q,hQ⟩ := TreeRec.pairBox h P N
  obtain ⟨U,hU⟩ := TreeRec.pairBox h W W
  obtain ⟨T,hT⟩ := h.power U
  obtain ⟨Z,hZ⟩ := TreeRec.pairBox h Q T
  obtain ⟨V,hV⟩ : ∃ V, ∀ z, s.mem z V ↔ s.mem z Z ∧
    ∃ I a p, z = s.pair (s.pair I a) p ∧ Canon s N W σ I p := by separate_fo h
  refine ⟨V,?_⟩
  intro I a p fi
  refine (hV _).trans ⟨?_,fun ca => ⟨?_,I,a,p,rfl,ca⟩⟩
  · rintro ⟨_,_,_,_,eq,ca⟩
    obtain ⟨e,rfl⟩ := h.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact ca
  · have an := fi.1 _ (fi.2.1 a (.inl rfl))
    apply hZ _ _ (hQ _ _ ((hP _).mpr fi.1) an)
    apply (hT _).mpr
    intro z hz
    obtain ⟨_,_,sp⟩ := ca
    obtain ⟨x,y,rfl,hx,hy⟩ := sp.clean _ hz
    exact hU _ _ hx hy

end ZF.Restore
