import ZF.TowerBridge

/-! Internally finite supports. Finiteness means membership in every
family of subsets containing the empty set and closed under adjoining
one point. The induction instances for union and image are first-order. -/
namespace ZF.Tower
open Code.Support
variable {M : Type} (s : Str M)

def Adjoin (F x P : M) := ∀ y, s.mem y P ↔ s.mem y F ∨ y = x
def Fin (W F : M) : Prop :=
  Sub s F W ∧ ∀ I, s.mem s.zero I →
    (∀ D x P, s.mem D I → s.mem x W → Adjoin s D x P → s.mem P I) → s.mem F I

def Stabilizer (G A F D : M) :=
  ∀ g, s.mem g D ↔ s.mem g G ∧ ∀ x, s.mem x F → act s A g x x

def Supports (G W A S : M) :=
  ∀ D, s.mem D S ↔ ∃ F, Fin s W F ∧ Stabilizer s G A F D

def Permutations (G W A : M) : Prop :=
  (∀ g, s.mem g G → Perm s W A g) ∧
  (∀ g, s.mem g G → ∃ j, s.mem j G ∧ Inverse s W A g j) ∧
  (∀ g j, s.mem g G → s.mem j G → ∃ k, s.mem k G ∧ Conj s W A g j k)

def Invariant (G W A X : M) :=
  Sub s X W ∧ ∀ g x y, s.mem g G → s.mem x X → s.mem y W → act s A g x y → s.mem y X

variable {s} {G W A S F D X P g : M}

theorem fin0 (h : Models s) (W : M) : Fin s W s.zero :=
  ⟨fun x hx => (h.empty x hx).elim,fun _ hz _ => hz⟩

theorem finIns {x : M} (hf : Fin s W F) (hx : s.mem x W) (hp : Adjoin s F x P) :
    Fin s W P := by
  refine ⟨?_,fun I z f => f _ _ _ (hf.2 I z f) hx hp⟩
  intro y hy
  rcases (hp _).mp hy with e|rfl
  · exact hf.1 _ e
  · exact hx

theorem finUnion (h : Models s) (hf : Fin s W F) (hd : Fin s W D) :
    ∃ P, Fin s W P ∧ Sub s F P ∧ Sub s D P := by
  obtain ⟨U,hu⟩ := h.power W
  obtain ⟨I,hi⟩ : ∃ I, ∀ u, s.mem u I ↔ s.mem u U ∧
      ∃ Q, Fin s W Q ∧ Sub s u Q ∧ Sub s D Q := by separate_fo h
  suffices s.mem F I from ((hi _).mp this).2
  apply hf.2 I
  · exact (hi _).mpr ⟨(hu _).mpr (fin0 h W).1,D,hd,(fin0 h D).1,fun _ e => e⟩
  · intro a x b ha hx hb
    obtain ⟨au,Q,hq,aq,dq⟩ := (hi _).mp ha
    obtain ⟨R,hr⟩ := h.adjoin Q x
    refine (hi _).mpr ⟨(hu b).mpr ?_,R,finIns hq hx hr,?_,fun y hy => (hr _).mpr (.inl (dq y hy))⟩
    · intro y hy
      rcases (hb _).mp hy with ya|rfl
      · exact (hu _).mp au y ya
      · exact hx
    · intro y hy
      exact (hr _).mpr (((hb _).mp hy).imp_left (aq y))

theorem finImage (h : Models s) (pg : Perm s W A g) (hf : Fin s W F) :
    ∃ P, Fin s W P ∧ ∀ x y, s.mem x F → s.mem y W → act s A g x y → s.mem y P := by
  obtain ⟨U,hu⟩ := h.power W
  obtain ⟨I,hi⟩ : ∃ I, ∀ u, s.mem u I ↔ s.mem u U ∧
      ∃ Q, Fin s W Q ∧ ∀ x y, s.mem x u → s.mem y W → act s A g x y → s.mem y Q := by
    separate_fo h
  suffices s.mem F I from ((hi _).mp this).2
  apply hf.2 I
  · exact (hi _).mpr ⟨(hu _).mpr (fin0 h W).1,s.zero,fin0 h W,fun x _ hx => (h.empty _ hx).elim⟩
  · intro a x b ha hx hb
    obtain ⟨au,Q,hq,aq⟩ := (hi _).mp ha
    obtain ⟨y,hy,xy⟩ := pg.1 x hx
    obtain ⟨R,hr⟩ := h.adjoin Q y
    refine (hi _).mpr ⟨(hu b).mpr ?_,R,finIns hq hy hr,?_⟩
    · intro v hv
      rcases (hb _).mp hv with va|rfl
      · exact (hu _).mp au v va
      · exact hx
    · intro v w hv hw vw
      apply (hr _).mpr
      rcases (hb _).mp hv with va|rfl
      · exact .inl (aq _ _ va hw vw)
      · exact .inr (pg.2.2.1 _ _ _ hx hw hy vw xy)

theorem stabilizer (h : Models s) (G A F : M) : ∃ D, Stabilizer s G A F D := by
  unfold Stabilizer
  separate_fo h

theorem supports (h : Models s) (G W A : M) : ∃ S, Supports s G W A S := by
  obtain ⟨P,hp⟩ := h.power G
  obtain ⟨B,hb⟩ : ∃ B, ∀ D, s.mem D B ↔ s.mem D P ∧
      ∃ F, Fin s W F ∧ Stabilizer s G A F D := by separate_fo h
  refine ⟨B,fun D => (hb D).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨F,_,hf⟩ := e
  exact (hp _).mpr fun g hg => ((hf _).mp hg).1

theorem basis (h : Models s) (ss : Supports s G W A S) : Basis s G S := by
  constructor
  · obtain ⟨D,hd⟩ := stabilizer h G A s.zero
    exact ⟨D,(ss _).mpr ⟨s.zero,fin0 h W,hd⟩⟩
  constructor
  · intro D hd
    obtain ⟨F,_,hf⟩ := (ss _).mp hd
    exact fun g hg => ((hf g).mp hg).1
  · intro D E hd he
    obtain ⟨F,hf,fd⟩ := (ss _).mp hd
    obtain ⟨R,hr,re⟩ := (ss _).mp he
    obtain ⟨P,hp,fp,rp⟩ := finUnion h hf hr
    obtain ⟨U,hu⟩ := stabilizer h G A P
    refine ⟨U,(ss _).mpr ⟨P,hp,hu⟩,?_,?_⟩
    · intro g hg
      obtain ⟨gg,fix⟩ := (hu _).mp hg
      exact (fd _).mpr ⟨gg,fun x hx => fix x (fp _ hx)⟩
    · intro g hg
      obtain ⟨gg,fix⟩ := (hu _).mp hg
      exact (re _).mpr ⟨gg,fun x hx => fix x (rp _ hx)⟩

theorem fixed (h : Models s) (ss : Supports s G W A S) : Fixed s G S W A := by
  intro x hx
  obtain ⟨P,hp⟩ := h.adjoin s.zero x
  obtain ⟨D,hd⟩ := stabilizer h G A P
  exact ⟨D,(ss _).mpr ⟨P,finIns (fin0 h W) hx hp,hd⟩,
    fun g _ dg => ((hd g).mp dg).2 x ((hp x).mpr (.inr rfl))⟩

theorem action (h : Models s) (ss : Supports s G W A S) (ac : Permutations s G W A) :
    Action s G S W A := by
  refine ⟨ac.1,ac.2.1,?_⟩
  intro g D hg hd
  obtain ⟨F,hf,fd⟩ := (ss _).mp hd
  obtain ⟨P,hp,pi⟩ := finImage h (ac.1 _ hg) hf
  obtain ⟨R,pr⟩ := stabilizer h G A P
  refine ⟨R,(ss _).mpr ⟨P,hp,pr⟩,?_⟩
  intro j hj rj
  obtain ⟨k,hk,ck⟩ := ac.2.2 _ _ hg hj
  refine ⟨k,hk,(fd _).mpr ⟨hk,?_⟩,ck⟩
  intro x xf
  have hx := hf.1 _ xf
  obtain ⟨y,hy,gxy⟩ := (ac.1 _ hg).1 _ hx
  have jyy := ((pr j).mp rj).2 y (pi x y xf hy gxy)
  obtain ⟨z,hz,kxz⟩ := (ac.1 _ hk).1 _ hx
  have gzy := ck _ _ _ _ hx hy hy hz gxy jyy kxz
  exact (ac.1 _ hg).2.2.2 _ _ _ hz hx hy gzy gxy ▸ kxz

end ZF.Tower
