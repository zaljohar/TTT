import ZF.OrbitMatchStab

/-! Match the orbits separately for each possible stabilizer. A common
    choice on the two sides assigns one stabilizer to each signature.
    This prevents an orbit from being used twice. -/
namespace ZF.Orbit
open Tower Stage
variable {M : Type} (s : Str M)

def Fibre (G A D H U : M) := s.mem U D ∧ Realizes s G A U H

def FibreBij (G A B D E H m : M) : Prop :=
  (∀ U, Fibre s G A D H U → ∃ V, Fibre s G B E H V ∧ Graph s m U V) ∧
  (∀ V, Fibre s G B E H V → ∃ U, Fibre s G A D H U ∧ Graph s m U V) ∧
  (∀ U V W, Fibre s G A D H U → Fibre s G B E H V → Fibre s G B E H W →
    Graph s m U V → Graph s m U W → V = W) ∧
  (∀ U W V, Fibre s G A D H U → Fibre s G A D H W → Fibre s G B E H V →
    Graph s m U V → Graph s m W V → U = W)

def Multiplicities (G A B D E : M) :=
  ∀ H, Sub s H G → ∃ m, FibreBij s G A B D E H m

def Options (G A B D E C H W : M) :=
  ∀ m, s.mem m W ↔ Sub s m C ∧ FibreBij s G A B D E H m

def MapAt (G A B D E C J H m : M) :=
  ∃ W, Options s G A B D E C H W ∧ Graph s J W m

def Maps (G A B D E C J : M) :=
  ∀ H, Sub s H G → ∃ m, FibreBij s G A B D E H m ∧
    ∀ z, MapAt s G A B D E C J H z ↔ z = m

def Joined (G A B D E C J K U V : M) :=
  ∃ H m, Chosen s G A K U H ∧ Chosen s G B K V H ∧
    MapAt s G A B D E C J H m ∧ Graph s m U V

variable {s} {G X A Y B D E C J K : M}

lemma collect_maps (h : Models s) (hc : ∀ U V, s.mem U D → s.mem V E → Graph s C U V)
    (equal : Multiplicities s G A B D E) : ∃ J, Maps s G A B D E C J := by
  obtain ⟨P,hP⟩ := h.power C
  obtain ⟨Q,hQ⟩ := h.power P
  obtain ⟨J,hJ⟩ := h.choice Q
  refine ⟨J,?_⟩
  intro H hh
  obtain ⟨p,hp⟩ := equal _ hh
  obtain ⟨q,hq⟩ : ∃ q, ∀ z, s.mem z q ↔ s.mem z C ∧ s.mem z p := by separate_fo h
  have bq : FibreBij s G A B D E H q := by
    refine ⟨?_,?_,?_,?_⟩
    · intro U hu
      obtain ⟨V,hv,m⟩ := hp.1 _ hu
      exact ⟨V,hv,(hq _).mpr ⟨hc _ _ hu.1 hv.1,m⟩⟩
    · intro V hv
      obtain ⟨U,hu,m⟩ := hp.2.1 _ hv
      exact ⟨U,hu,(hq _).mpr ⟨hc _ _ hu.1 hv.1,m⟩⟩
    · exact fun _ _ _ x y z a b => hp.2.2.1 _ _ _ x y z ((hq _).mp a).2 ((hq _).mp b).2
    · exact fun _ _ _ x y z a b => hp.2.2.2 _ _ _ x y z ((hq _).mp a).2 ((hq _).mp b).2
  obtain ⟨W,hW⟩ : ∃ W, ∀ m, s.mem m W ↔ s.mem m P ∧ FibreBij s G A B D E H m := by
    separate_fo h
  have op : Options s G A B D E C H W :=
    fun m => (hW _).trans (and_congr (hP m) Iff.rfl)
  have qw := (op q).mpr ⟨fun z hz => ((hq z).mp hz).1,bq⟩
  have wq := (hQ W).mpr (fun m hm => ((hW m).mp hm).1)
  obtain ⟨m,hm,choose⟩ := hJ W wq ⟨q,qw⟩
  refine ⟨m,((op _).mp hm).2,fun z => ⟨?_,fun e => ⟨W,op,(choose _).mpr e⟩⟩⟩
  rintro ⟨V,hv,w⟩
  have eq := h.ext (a := V) (b := W) (fun u => (hv u).trans (op u).symm)
  subst V
  exact (choose z).mp w

lemma choose_real {U H : M} (h : Models s) (laws : Synchronous s G X A Y B)
    (ng : ∃ g, s.mem g G) (dx : Classes s G X A D) (sel : Selector s G K)
    (du : s.mem U D) (ch : Chosen s G A K U H) : Realizes s G A U H := by
  obtain ⟨H',hu,hc⟩ := canonical h laws ng dx sel du
  exact ((hc _).mp ch).symm ▸ hu

lemma join_maps (h : Models s) (laws : Synchronous s G X A Y B)
    (ng : ∃ g, s.mem g G) (dx : Classes s G X A D) (dy : Classes s G Y B E)
    (equal : Multiplicities s G A B D E) : ∃ p, Correspond s G A B D E p := by
  obtain ⟨C,hC⟩ := TreeRec.pairBox h D E
  obtain ⟨J,hJ⟩ := collect_maps h hC equal
  obtain ⟨K,hK⟩ := selector h G
  obtain ⟨p,hp⟩ : ∃ p, ∀ z, s.mem z p ↔ s.mem z C ∧
      ∃ U V, z = s.pair U V ∧ s.mem U D ∧ s.mem V E ∧ Joined s G A B D E C J K U V := by
    separate_fo h
  have join {U V : M} (du : s.mem U D) (ev : s.mem V E) :
      Graph s p U V ↔ Joined s G A B D E C J K U V := by
    refine (hp _).trans ⟨?_,fun a => ⟨hC _ _ du ev,U,V,rfl,du,ev,a⟩⟩
    rintro ⟨_,U',V',e,_,_,j⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact j
  refine ⟨p,⟨?_,?_,?_,?_⟩,?_⟩
  · intro U du
    obtain ⟨H,hu,ch⟩ := canonical h laws ng dx hK du
    obtain ⟨m,bm,cm⟩ := hJ _ hu.1
    obtain ⟨V,⟨ev,hv⟩,uv⟩ := bm.1 U ⟨du,hu⟩
    have cu := (ch _).mpr rfl
    have cv := same_choice laws ng h dx dy du ev hu hv cu
    exact ⟨V,ev,(join du ev).mpr ⟨H,m,cu,cv,(cm _).mpr rfl,uv⟩⟩
  · intro V ev
    obtain ⟨H,hv,ch⟩ := canonical h laws.flip ng dy hK ev
    obtain ⟨m,bm,cm⟩ := hJ _ hv.1
    obtain ⟨U,⟨du,hu⟩,uv⟩ := bm.2.1 V ⟨ev,hv⟩
    have cv := (ch _).mpr rfl
    have cu := same_choice laws.flip ng h dy dx ev du hv hu cv
    exact ⟨U,du,(join du ev).mpr ⟨H,m,cu,cv,(cm _).mpr rfl,uv⟩⟩
  · intro U V W du ev ew uv uw
    obtain ⟨H,hu,ch⟩ := canonical h laws ng dx hK du
    obtain ⟨m,bm,cm⟩ := hJ _ hu.1
    obtain ⟨I,n,cu,cv,cn,nv⟩ := (join du ev).mp uv
    obtain ⟨I',n',cu',cw,cn',nw⟩ := (join du ew).mp uw
    have e := (ch _).mp cu
    have e' := (ch _).mp cu'
    subst I I'
    have a := (cm _).mp cn
    have a' := (cm _).mp cn'
    subst n n'
    exact bm.2.2.1 U V W ⟨du,hu⟩ ⟨ev,choose_real h laws.flip ng dy hK ev cv⟩
      ⟨ew,choose_real h laws.flip ng dy hK ew cw⟩ nv nw
  · intro U W V du dw ev uv wv
    obtain ⟨H,hv,ch⟩ := canonical h laws.flip ng dy hK ev
    obtain ⟨m,bm,cm⟩ := hJ _ hv.1
    obtain ⟨I,n,cu,cv,cn,nu⟩ := (join du ev).mp uv
    obtain ⟨I',n',cw,cv',cn',nw⟩ := (join dw ev).mp wv
    have e := (ch _).mp cv
    have e' := (ch _).mp cv'
    subst I I'
    have a := (cm _).mp cn
    have a' := (cm _).mp cn'
    subst n n'
    exact bm.2.2.2 U W V ⟨du,choose_real h laws ng dx hK du cu⟩
      ⟨dw,choose_real h laws ng dx hK dw cw⟩ ⟨ev,hv⟩ nu nw
  · intro U V du ev uv
    obtain ⟨I,_,cu,cv,_⟩ := (join du ev).mp uv
    exact common_stab (choose_real h laws ng dx hK du cu)
      (choose_real h laws.flip ng dy hK ev cv)

theorem from_multiplicities (h : Models s) (laws : Synchronous s G X A Y B)
    (ng : ∃ g, s.mem g G) (dx : Classes s G X A D) (dy : Classes s G Y B E)
    (equal : Multiplicities s G A B D E) : ∃ f, Isomorphism s G X A Y B f := by
  obtain ⟨p,hp⟩ := join_maps h laws ng dx dy equal
  exact assemble_classes h laws ng dx dy hp

def countPrinciple (s : Str M) : Prop :=
  ∀ G X A Y B, Synchronous s G X A Y B → (∃ g, s.mem g G) →
    ∃ D E, Classes s G X A D ∧ Classes s G Y B E ∧
      (Multiplicities s G A B D E → ∃ f, Isomorphism s G X A Y B f)

def countSentence : Sentence countPrinciple := by reify_fo
theorem countClosed : (purify countSentence.form).Closed := by
  apply purify_closed
  check_fo_closed

theorem pure_multiplicities : Proves PureZFC (purify countSentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro U _ r h v
  apply (countSentence.correct r v).mpr
  intro G X A Y B laws ng
  obtain ⟨D,dx⟩ := classes h G X A
  obtain ⟨E,dy⟩ := classes h G Y B
  exact ⟨D,E,dx,dy,from_multiplicities h laws ng dx dy⟩

end ZF.Orbit
