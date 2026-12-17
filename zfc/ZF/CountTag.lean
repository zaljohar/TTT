import ZF.CountPair
import ZF.CountRecord

/-! The two incidence bits for each test vertex are encoded over an
arbitrary internal pairing set. Both loops use internal finite induction. -/
namespace ZF.Orbit
open Tower Ray Stage
variable {M : Type} (s : Str M)

def Bit (a b T x y : M) := (s.mem x T ∧ y = a) ∨ (¬ s.mem x T ∧ y = b)

def SameRow (E F x g j : M) :=
  ∀ y u v, s.mem y F → Graph s g x u → Graph s j x v →
    ((u = y ↔ v = y) ∧ (Edge s E u y ↔ Edge s E v y))

def RowTag (G E F K x : M) := ∃ f, Tags s G K f ∧
  ∀ g j z, s.mem g G → s.mem j G → s.mem z K → Graph s f g z → Graph s f j z → SameRow s E F x g j

def RecordTag (G E F T K : M) := ∃ f, Tags s G K f ∧
  ∀ g j z, s.mem g G → s.mem j G → s.mem z K → Graph s f g z → Graph s f j z →
    SameRecord s E F T g j

variable {s} {W E G A F T K x y : M}

theorem bitTags (h : Models s) (pk : Pairable s K) (G T : M) :
    ∃ f, Tags s G K f ∧ ∀ g j z, Graph s f g z → Graph s f j z → (s.mem g T ↔ s.mem j T) := by
  obtain ⟨a,b,ha,hb,ne⟩ := pk.1
  obtain ⟨B,hb'⟩ := TreeRec.pairBox h G K
  obtain ⟨f,hf⟩ : ∃ f, ∀ t, s.mem t f ↔ s.mem t B ∧
      ∃ g z, t = s.pair g z ∧ Bit s a b T g z := by separate_fo h
  have read (g z) (gz : Graph s f g z) : s.mem g T ↔ z = a := by
    obtain ⟨_,_,_,e,d⟩ := (hf _).mp gz
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    rcases d with ⟨p,rfl⟩|⟨p,rfl⟩
    · exact iff_of_true p rfl
    · exact iff_of_false p ne.symm
  refine ⟨f,?_,fun _ _ _ g j => (read _ _ g).trans (read _ _ j).symm⟩
  intro g hg
  by_cases p : s.mem g T
  · exact ⟨a,ha,(hf _).mpr ⟨hb' _ _ hg ha,g,a,rfl,.inl ⟨p,rfl⟩⟩⟩
  · exact ⟨b,hb,(hf _).mpr ⟨hb' _ _ hg hb,g,b,rfl,.inr ⟨p,rfl⟩⟩⟩

theorem twoBits (h : Models s) (pk : Pairable s K) (ag : Automorphisms s W E G A) (x y : M) :
    ∃ f, Tags s G K f ∧ ∀ g j z u v, s.mem g G → s.mem j G → s.mem z K →
      Graph s f g z → Graph s f j z → Graph s g x u → Graph s j x v →
      (u = y ↔ v = y) ∧ (Edge s E u y ↔ Edge s E v y) := by
  obtain ⟨P,hp⟩ : ∃ P, ∀ g, s.mem g P ↔ s.mem g G ∧ Graph s g x y := by separate_fo h
  obtain ⟨Q,hq⟩ : ∃ Q, ∀ g, s.mem g Q ↔ s.mem g G ∧
    ∃ u, Graph s g x u ∧ Edge s E u y := by separate_fo h
  have pe (g u) (hg : s.mem g G) (gu : Graph s g x u) : u = y ↔ s.mem g P :=
    ⟨fun e => (hp _).mpr ⟨hg,e ▸ gu⟩,fun e =>
      (((ag.1 _).mp hg).2.2.2 _ _ _ _ gu ((hp _).mp e).2).1.mp rfl⟩
  have qe (g u) (hg : s.mem g G) (gu : Graph s g x u) : Edge s E u y ↔ s.mem g Q := by
    refine ⟨fun e => (hq _).mpr ⟨hg,u,gu,e⟩,?_⟩
    intro q
    obtain ⟨_,w,gw,we⟩ := (hq _).mp q
    obtain rfl := (((ag.1 _).mp hg).2.2.2 _ _ _ _ gu gw).1.mp rfl
    exact we
  obtain ⟨f,tf,ef⟩ := bitTags h pk G P
  obtain ⟨a,ta,ea⟩ := bitTags h pk G Q
  obtain ⟨p,pm⟩ := pk.2
  obtain ⟨r,tr,er⟩ := joinTags h pm tf ta
  refine ⟨r,tr,?_⟩
  intro g j z u v hg hj hz gz jz gu jv
  obtain ⟨_,_,_,_,a,b,c,d⟩ := er _ _ _ hz gz jz
  exact ⟨(pe _ _ hg gu).trans ((ef _ _ _ a b).trans (pe _ _ hj jv).symm),
    (qe _ _ hg gu).trans ((ea _ _ _ c d).trans (qe _ _ hj jv).symm)⟩

theorem rowTag (h : Models s) (pk : Pairable s K) (ag : Automorphisms s W E G A)
    (ff : Tower.Fin s W F) (x : M) : RowTag s G E F K x := by
  obtain ⟨P,hp⟩ := h.power W
  obtain ⟨I,hi⟩ : ∃ I, ∀ D, s.mem D I ↔ s.mem D P ∧ RowTag s G E D K x := by separate_fo h
  suffices s.mem F I from ((hi _).mp this).2
  apply ff.2 I
  · obtain ⟨f,tf,_⟩ := bitTags h pk G G
    exact (hi _).mpr ⟨(hp _).mpr (fin0 h W).1,f,tf,
      fun _ _ _ _ _ _ _ _ y _ _ hy => (h.empty y hy).elim⟩
  · intro D y L hd hy ins
    obtain ⟨dp,f,tf,ef⟩ := (hi _).mp hd
    obtain ⟨a,ta,ea⟩ := twoBits h pk ag x y
    obtain ⟨p,pm⟩ := pk.2
    obtain ⟨r,tr,er⟩ := joinTags h pm tf ta
    refine (hi _).mpr ⟨(hp _).mpr ?_,r,tr,?_⟩
    · intro t ht
      rcases (ins _).mp ht with e|rfl
      · exact (hp _).mp dp _ e
      · exact hy
    · intro g j z hg hj hz gz jz t u v ht gu jv
      obtain ⟨_,_,hu,hv,a,b,c,d⟩ := er _ _ _ hz gz jz
      rcases (ins _).mp ht with e|rfl
      · exact ef _ _ _ hg hj hu a b _ _ _ e gu jv
      · exact ea _ _ _ _ _ hg hj hv c d gu jv

theorem recordTag (h : Models s) (pk : Pairable s K) (ag : Automorphisms s W E G A)
    (ff : Tower.Fin s W F) (ft : Tower.Fin s W T) : RecordTag s G E F T K := by
  obtain ⟨P,hp⟩ := h.power W
  obtain ⟨I,hi⟩ : ∃ I, ∀ D, s.mem D I ↔ s.mem D P ∧ RecordTag s G E F D K := by separate_fo h
  suffices s.mem T I from ((hi _).mp this).2
  apply ft.2 I
  · obtain ⟨f,tf,_⟩ := bitTags h pk G G
    exact (hi _).mpr ⟨(hp _).mpr (fin0 h W).1,f,tf,
      fun _ _ _ _ _ _ _ _ x _ _ _ hx => (h.empty x hx).elim⟩
  · intro D x L hd hx ins
    obtain ⟨dp,f,tf,ef⟩ := (hi _).mp hd
    obtain ⟨a,ta,ea⟩ := rowTag h pk ag ff x
    obtain ⟨p,pm⟩ := pk.2
    obtain ⟨r,tr,er⟩ := joinTags h pm tf ta
    refine (hi _).mpr ⟨(hp _).mpr ?_,r,tr,?_⟩
    · intro t ht
      rcases (ins _).mp ht with e|rfl
      · exact (hp _).mp dp _ e
      · exact hx
    · intro g j z hg hj hz gz jz t y u v ht hy gu jv
      obtain ⟨_,_,hu,hv,a,b,c,d⟩ := er _ _ _ hz gz jz
      rcases (ins _).mp ht with e|rfl
      · exact ef _ _ _ hg hj hu a b _ _ _ _ e hy gu jv
      · exact ea _ _ _ hg hj hv c d _ _ _ hy gu jv
end ZF.Orbit
