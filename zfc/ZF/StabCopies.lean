import ZF.StabEncode
import ZF.CountPair

/-!
Many copies of an exact stabilizer. Adjoin arbitrary unions of the
other orbits to a subset concentrated on one orbit. All computations
take place on actual sets in the model, including the injection into
the family of orbits with the prescribed stabilizer.
-/
namespace ZF.Stab
open Stage Tower Orbit
variable {M : Type} (s : Str M)

def Expand (X Z P V : M) :=
  ∀ x, s.mem x V ↔ s.mem x X ∧ (s.mem x Z ∨ ∃ U, s.mem U P ∧ s.mem x U)

def Delete (D O D' : M) := ∀ U, s.mem U D' ↔ s.mem U D ∧ U ≠ O

def ClassSet (G C E H L : M) := ∀ U, s.mem U L ↔ Fibre s G C E H U

def Pow (X P : M) := ∀ Z, s.mem Z P ↔ Sub s Z X

variable {s} {G X B Y C S D D' O Z P Q V W E H L K T g : M}

lemma same_orbit (dx : Partition s G X B D) {U x y : M}
    (du : s.mem U D) (hx : s.mem x X) (hy : s.mem y X)
    (hg : s.mem g G) (xy : act s B g x y) : s.mem x U ↔ s.mem y U := by
  constructor
  · intro xu
    obtain ⟨A,da,ya⟩ := dx.2.1 _ hy
    obtain rfl := dx.2.2.2 _ _ _ _ _ du da xu ya hg xy
    exact ya
  · intro yu
    obtain ⟨A,da,xa⟩ := dx.2.1 _ hx
    obtain rfl := dx.2.2.2 _ _ _ _ _ da du xa yu hg xy
    exact xa

lemma expand_fixed (dx : Partition s G X B D) (pd : Sub s P D)
    (ex : Expand s X Z P V) (hg : s.mem g G) (cz : Carries s X B g Z Z) :
    Carries s X B g V V := by
  intro x y hx hy xy
  rw [ex x,ex y,and_iff_right hx,and_iff_right hy,cz _ _ hx hy xy]
  apply or_congr Iff.rfl
  exact ⟨fun ⟨U,pu,xu⟩ => ⟨U,pu,(same_orbit dx (pd _ pu) hx hy hg xy).mp xu⟩,
    fun ⟨U,pu,yu⟩ => ⟨U,pu,(same_orbit dx (pd _ pu) hx hy hg xy).mpr yu⟩⟩

lemma inside (dx : Partition s G X B D) (od : s.mem O D)
    (del : Delete s D O D') (pd : Sub s P D') (ex : Expand s X Z P V)
    {x : M} (xo : s.mem x O) : s.mem x V ↔ s.mem x Z := by
  refine (ex _).trans ⟨?_,fun xz => ⟨dx.1 _ od _ xo,.inl xz⟩⟩
  rintro ⟨_,(xz|⟨U,up,xu⟩)⟩
  · exact xz
  obtain ⟨ud,ne⟩ := (del _).mp (pd _ up)
  obtain ⟨j,hj,xx⟩ := dx.2.2.1 _ _ _ od xo xo
  exact (ne (dx.2.2.2 _ _ _ _ _ ud od xu xo hj xx)).elim

lemma outside (dx : Partition s G X B D) (od : s.mem O D) (zo : Sub s Z O)
    (del : Delete s D O D') (pd : Sub s P D') (ex : Expand s X Z P V)
    {x U : M} (ud : s.mem U D) (ne : U ≠ O) (xu : s.mem x U) :
    s.mem x V ↔ s.mem U P := by
  refine (ex _).trans ⟨?_,fun up => ⟨dx.1 _ ud _ xu,.inr ⟨U,up,xu⟩⟩⟩
  obtain ⟨j,hj,xx⟩ := dx.2.2.1 _ _ _ ud xu xu
  rintro ⟨_,(xz|⟨A,ap,xa⟩)⟩
  · exact (ne (dx.2.2.2 _ _ _ _ _ ud od xu (zo _ xz) hj xx)).elim
  · obtain rfl := dx.2.2.2 _ _ _ _ _ ud ((del _).mp (pd _ ap)).1 xu xa hj xx
    exact ap

lemma reconstruct (dx : Partition s G X B D) (od : s.mem O D) (zo : Sub s Z O)
    (del : Delete s D O D') (pd : Sub s P D') (ex : Expand s X Z P V)
    (hg : s.mem g G) (cv : Carries s X B g V V) : Carries s X B g Z Z := by
  intro x y hx hy xy
  have eq := same_orbit dx od hx hy hg xy
  by_cases xo : s.mem x O
  · rw [← inside dx od del pd ex xo,← inside dx od del pd ex (eq.mp xo)]
    exact cv x y hx hy xy
  · exact iff_of_false (fun e => xo (zo _ e)) (fun e => xo (eq.mpr (zo _ e)))

lemma expand_distinct (h : Models s) (laws : Synchronous s G X B Y C)
    (ng : ∃ j, s.mem j G) (cd : Classes s G X B D) (od : s.mem O D)
    (zo : Sub s Z O) (del : Delete s D O D')
    (pd : Sub s P D') (qd : Sub s Q D') (ex : Expand s X Z P V)
    (ey : Expand s X Z Q W) (hg : s.mem g G) (cv : Carries s X B g V W) :
    P = Q := by
  have dx := partition h laws ng cd
  apply h.ext
  intro U
  by_cases ud : s.mem U D'
  · obtain ⟨uu,ne⟩ := (del _).mp ud
    obtain ⟨x,hx,cl⟩ := (cd _).mp uu
    have xu := (cl _).mpr ⟨hx,fix laws ng hx⟩
    obtain ⟨y,hy,xy⟩ := (laws.1 _ hg).1.1 _ hx
    have yu := (same_orbit dx uu hx hy hg xy).mp xu
    rw [← outside dx od zo del pd ex uu ne xu,← outside dx od zo del qd ey uu ne yu]
    exact cv _ _ hx hy xy
  · exact iff_of_false (fun e => ud (pd _ e)) (fun e => ud (qd _ e))

lemma expand_power (h : Models s) (nx : Next s G S X B Y C)
    (dx : Partition s G X B D) (od : s.mem O D) (zo : Sub s Z O)
    (del : Delete s D O D') (pd : Sub s P D') (ex : Expand s X Z P V)
    (zy : s.mem Z Y) : s.mem V Y ∧
      ∀ g, s.mem g G → (act s C g Z Z ↔ act s C g V V) := by
  have pd' : Sub s P D := fun _ e => ((del _).mp (pd _ e)).1
  obtain ⟨_,F,hf,cz⟩ := (nx.1 _).mp zy
  have vy := (nx.1 V).mpr ⟨fun _ e => ((ex _).mp e).1,F,hf,
    fun g hg gf => expand_fixed dx pd' ex hg (cz _ hg gf)⟩
  refine ⟨vy,?_⟩
  intro g hg
  rw [transfer h nx.2 hg zy zy,transfer h nx.2 hg vy vy]
  exact ⟨expand_fixed dx pd' ex hg,reconstruct dx od zo del pd ex hg⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem copies (h : Models s) (laws : Synchronous s G X B Y C)
    (ng : ∃ g, s.mem g G) (nx : Next s G S X B Y C)
    (cd : Classes s G X B D) (ce : Classes s G Y C E)
    (sh : Sub s H G) (ex : Exact s G X B Y C H) (cl : ClassSet s G C E H L) :
    ∃ O D' T, s.mem O D ∧ Delete s D O D' ∧ Pow s D' T ∧ Embeds s T L := by
  obtain ⟨x,Z,hx,zy,sub,hz⟩ := ex
  obtain ⟨O,co⟩ := class_exists h G X B x
  have od := (cd _).mpr ⟨x,hx,co⟩
  have zo : Sub s Z O := fun _ e => (co _).mpr ⟨((nx.1 _).mp zy).1 _ e,sub _ e⟩
  obtain ⟨D',del⟩ : ∃ D', Delete s D O D' := by unfold Delete; separate_fo h
  obtain ⟨T,ht⟩ := h.power D'
  obtain ⟨R,hr⟩ := TreeRec.pairBox h T L
  obtain ⟨f,hf⟩ : ∃ f, ∀ z, s.mem z f ↔ s.mem z R ∧
    ∃ P U V, z = s.pair P U ∧ s.mem V U ∧ Expand s X Z P V := by separate_fo h
  refine ⟨O,D',T,od,del,ht,tags_embed h (f := f) ?_ ?_⟩
  · intro P pt
    obtain ⟨V,ev⟩ : ∃ V, Expand s X Z P V := by unfold Expand; separate_fo h
    obtain ⟨vy,eq⟩ := expand_power h nx (partition h laws ng cd) od zo del ((ht _).mp pt) ev zy
    obtain ⟨U,ue,vu⟩ := (partition h laws.flip ng ce).2.1 V vy
    have ul := (cl _).mpr ⟨ue,sh,V,vu,fun g hg => (hz _ hg).trans (eq _ hg)⟩
    exact ⟨U,ul,(hf _).mpr ⟨hr _ _ pt ul,P,U,V,rfl,vu,ev⟩⟩
  · intro P Q U pt qt ul pu qu
    obtain ⟨_,_,_,V,e,vu,ev⟩ := (hf _).mp pu
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨_,_,_,W,e,wu,ew⟩ := (hf _).mp qu
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    have dy := partition h laws.flip ng ce
    have ue := ((cl _).mp ul).1
    obtain ⟨g,hg,vw⟩ := dy.2.2.1 _ _ _ ue vu wu
    exact expand_distinct h laws ng cd od zo del ((ht _).mp pt) ((ht _).mp qt)
      ev ew hg ((transfer h nx.2 hg (dy.1 _ ue _ vu) (dy.1 _ ue _ wu)).mp vw)

end ZF.Stab
