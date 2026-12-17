import ZF.CountCarrier

/-! A finite labelled diagram has three parts: used labels, edges, and
the incidence relation of labels with the bits of their colour. A label
comes from K, a colour from P(K), so all three parts fit in P(K). -/
namespace ZF.Orbit
open Stage Tower Ray
variable {M : Type} (s : Str M)

def LabelMap (F K r : M) := Tags s F K r ∧
  ∀ x y u v, s.mem x F → s.mem y F → s.mem u K → s.mem v K →
    Graph s r x u → Graph s r y v → (x = y ↔ u = v)

def Used (F K r D : M) :=
  ∀ u, s.mem u D ↔ s.mem u K ∧ ∃ x, s.mem x F ∧ Graph s r x u

def Draw (E F K r p T : M) :=
  ∀ x y u v z, s.mem x F → s.mem y F → s.mem u K → s.mem v K → s.mem z K →
    Graph s r x u → Graph s r y v → act s p u v z → (Edge s E x y ↔ s.mem z T)

def Paint (F K V P r l p Q : M) :=
  ∀ x u c a v z, s.mem x F → s.mem u K → s.mem c V → s.mem a P → s.mem v K → s.mem z K →
    Graph s r x u → Col s x c → Graph s l c a → act s p u v z → (s.mem v a ↔ s.mem z Q)

def Diagram (E F K V P l p q z : M) :=
  ∃ r D T Q w, LabelMap s F K r ∧ Used s F K r D ∧ Draw s E F K r p T ∧
    Paint s F K V P r l p Q ∧ s.mem D P ∧ s.mem T P ∧ s.mem Q P ∧ s.mem w P ∧
    act s q D T w ∧ act s q w Q z

variable {s} {W E G A F K P r p q V l T Q D : M}

theorem finite_into_pairable (h : Models s) (pk : Pairable s K)
    (ff : Tower.Fin s W F) : Embeds s F K := by
  obtain ⟨D,hd⟩ := h.power W
  obtain ⟨I,hi⟩ : ∃ I, ∀ T, s.mem T I ↔ s.mem T D ∧ Embeds s T K := by separate_fo h
  suffices s.mem F I from ((hi _).mp this).2
  apply ff.2 I
  · exact (hi _).mpr ⟨(hd _).mpr (fin0 h W).1,s.zero,
      fun _ hx => (h.empty _ hx).elim,fun _ _ _ _ hx => (h.empty _ hx).elim⟩
  · intro T x U ht hx ins
    obtain ⟨td,r,tr,ir⟩ := (hi _).mp ht
    refine (hi _).mpr ⟨(hd _).mpr ?_,?_⟩
    · intro y hy
      rcases (ins _).mp hy with e|rfl
      · exact (hd _).mp td _ e
      · exact hx
    obtain ⟨a,b,ha,hb,ne⟩ := pk.1
    obtain ⟨p,pm⟩ := pk.2
    obtain ⟨R,hr⟩ := TreeRec.pairBox h U K
    obtain ⟨f,hf⟩ : ∃ f, ∀ t, s.mem t f ↔ s.mem t R ∧
      ∃ y z, t = s.pair y z ∧ ((y = x ∧ act s p a a z) ∨
        ∃ u, s.mem y T ∧ s.mem u K ∧ Graph s r y u ∧ act s p b u z) := by separate_fo h
    apply tags_embed (f := f) h
    · intro y hy
      rcases (ins _).mp hy with e|rfl
      · obtain ⟨u,hu,yu⟩ := tr _ e
        obtain ⟨z,hz,pz⟩ := pm.1 _ _ hb hu
        exact ⟨z,hz,(hf _).mpr ⟨hr _ _ hy hz,y,z,rfl,.inr ⟨u,e,hu,yu,pz⟩⟩⟩
      · obtain ⟨z,hz,pz⟩ := pm.1 _ _ ha ha
        exact ⟨z,hz,(hf _).mpr ⟨hr _ _ hy hz,y,z,rfl,.inl ⟨rfl,pz⟩⟩⟩
    · intro y v z _ _ hz yz vz
      obtain ⟨_,_,_,e,pp⟩ := (hf _).mp yz
      obtain ⟨_,_,_,e',qq⟩ := (hf _).mp vz
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
      rcases pp with ⟨ey,py⟩|⟨u,yt,hu,yu,py⟩ <;>
        rcases qq with ⟨ev,pv⟩|⟨w,vt,hw,vw,pv⟩
      · exact ey.trans ev.symm
      · exact (ne (pm.2 _ _ _ _ _ ha ha hb hw hz py pv).1).elim
      · exact (ne (pm.2 _ _ _ _ _ ha ha hb hu hz pv py).1).elim
      · exact (ir _ _ _ _ yt vt hu hw yu vw).mpr (pm.2 _ _ _ _ _ hb hu hb hw hz py pv).2

theorem draw (h : Models s) (E : M) (lm : LabelMap s F K r) (pm : PairingMap s K p)
    (pw : ∀ z, s.mem z P ↔ Tower.Sub s z K) :
    ∃ T, s.mem T P ∧ Draw s E F K r p T := by
  obtain ⟨T,ht⟩ : ∃ T, ∀ z, s.mem z T ↔ s.mem z K ∧
    ∃ x y u v, s.mem x F ∧ s.mem y F ∧ s.mem u K ∧ s.mem v K ∧
      Graph s r x u ∧ Graph s r y v ∧ act s p u v z ∧ Edge s E x y := by separate_fo h
  refine ⟨T,(pw _).mpr (fun _ e => ((ht _).mp e).1),?_⟩
  intro x y u v z hx hy hu hv hz xu yv uv
  refine ⟨fun e => (ht _).mpr ⟨hz,x,y,u,v,hx,hy,hu,hv,xu,yv,uv,e⟩,?_⟩
  intro e
  obtain ⟨_,a,b,c,d,ha,hb,hc,hd,ac,bd,cd,ab⟩ := (ht _).mp e
  obtain ⟨rfl,rfl⟩ := pm.2 _ _ _ _ _ hu hv hc hd hz uv cd
  obtain rfl := (lm.2 _ _ _ _ hx ha hu hu xu ac).mpr rfl
  obtain rfl := (lm.2 _ _ _ _ hy hb hv hv yv bd).mpr rfl
  exact ab

theorem paint (h : Models s) (lm : LabelMap s F K r) (cm : LabelMap s V P l)
    (pm : PairingMap s K p) (pw : ∀ z, s.mem z P ↔ Tower.Sub s z K) :
    ∃ Q, s.mem Q P ∧ Paint s F K V P r l p Q := by
  obtain ⟨Q,hq⟩ : ∃ Q, ∀ z, s.mem z Q ↔ s.mem z K ∧
    ∃ x u c a v, s.mem x F ∧ s.mem u K ∧ s.mem c V ∧ s.mem a P ∧ s.mem v K ∧
      Graph s r x u ∧ Col s x c ∧ Graph s l c a ∧ act s p u v z ∧ s.mem v a := by separate_fo h
  refine ⟨Q,(pw _).mpr (fun _ e => ((hq _).mp e).1),?_⟩
  intro x u c a v z hx hu hc ha hv hz xu xc ca uv
  refine ⟨fun e => (hq _).mpr ⟨hz,x,u,c,a,v,hx,hu,hc,ha,hv,xu,xc,ca,uv,e⟩,?_⟩
  intro e
  obtain ⟨_,y,w,d,b,t,hy,hw,hd,hb,ht,yw,yd,db,wt,tb⟩ := (hq _).mp e
  obtain ⟨rfl,rfl⟩ := pm.2 _ _ _ _ _ hu hv hw ht hz uv wt
  obtain rfl := (lm.2 _ _ _ _ hx hy hu hu xu yw).mpr rfl
  obtain rfl := xc.unique h yd
  obtain rfl := (cm.2 _ _ _ _ hc hd ha hb ca db).mp rfl
  exact tb

theorem diagram (h : Models s) (E : M) (pk : Pairable s K)
    (pm : PairingMap s K p) (qm : PairingMap s P q)
    (pw : ∀ z, s.mem z P ↔ Tower.Sub s z K) (cm : LabelMap s V P l)
    (ff : Tower.Fin s W F) : ∃ z, s.mem z P ∧ Diagram s E F K V P l p q z := by
  obtain ⟨r,rt,ri⟩ := finite_into_pairable h pk ff
  have lm : LabelMap s F K r := ⟨rt,ri⟩
  obtain ⟨D,hd⟩ : ∃ D, Used s F K r D := by unfold Used; separate_fo h
  have dp := (pw _).mpr (fun _ e => ((hd _).mp e).1)
  obtain ⟨T,ht,dr⟩ := draw h E lm pm pw
  obtain ⟨Q,hq,pa⟩ := paint h lm cm pm pw
  obtain ⟨w,hw,dt⟩ := qm.1 _ _ dp ht
  obtain ⟨z,hz,wq⟩ := qm.1 _ _ hw hq
  exact ⟨z,hz,r,D,T,Q,w,lm,hd,dr,pa,dp,ht,hq,hw,dt,wq⟩

end ZF.Orbit
