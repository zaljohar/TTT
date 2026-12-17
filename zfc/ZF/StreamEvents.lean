import ZF.StreamCut

/-!
# Finite simultaneous agreement of local events

An internal finite family has one common radius. Pulling it through the cut
map for that radius gives a bounded table on one-sided selections. The
finite ambiguity theorem yields a point and its shift that agree on the
entire family of events.
-/
namespace ZF.Stream
open Stage Ramsey TreeRec Ultra
variable {M : Type} (s : Str M)

def Radius (I n A : M) :=
  ∀ x y, s.mem x I → s.mem y I → Near s n x y → (s.mem x A ↔ s.mem y A)

def Events (I F : M) := ∀ A, s.mem A F → ∃ n, Num s n ∧ Radius s I n A

def Stable (N F x : M) :=
  ∀ y A, Point s N y → Step s N x y → s.mem A F → (s.mem x A ↔ s.mem y A)

def Table (N F Q P : M) :=
  ∀ f x A, Tuple s N N f → Graph s Q f x → s.mem A F →
    (Graph s P f A ↔ s.mem x A)

variable {s} {N n m I Q P F G A x : M}

theorem radius_bound (h : Models s) (hf : Finite s F) (ev : Events s I F) :
    ∃ n, Num s n ∧ ∀ A, s.mem A F → Radius s I n A := by
  obtain ⟨B,hB⟩ := h.power F
  obtain ⟨K,hK⟩ : ∃ K, ∀ X, s.mem X K ↔ s.mem X B ∧
      ∃ n, Num s n ∧ ∀ A, s.mem A X → Radius s I n A := by separate_fo h
  have base : s.mem s.zero K := (hK _).mpr ⟨(hB _).mpr (fun z e => (h.empty z e).elim),
    s.zero,numZero s,fun p hp => (h.empty p hp).elim⟩
  apply ((hK _).mp (hf K base ?_)).2
  intro X p Y hx xf hp hy
  obtain ⟨_,n,nn,ln⟩ := (hK _).mp hx
  obtain ⟨m,nm,lm⟩ := ev p hp
  have upper : ∃ k, Num s k ∧ Sub s n k ∧ Sub s m k := by
    rcases comparable h nn nm with le|lt
    · exact ⟨m,nm,fun i hi => strip (numGood h nm).1 le hi,fun _ => id⟩
    · exact ⟨n,nn,fun _ => id,fun i hi => (numGood h nn).1 _ _ lt hi⟩
  obtain ⟨k,nk,sn,sm⟩ := upper
  refine (hK _).mpr ⟨(hB _).mpr (fun z e => ((hy z).mp e).elim (xf z)
     (fun eq => eq.symm ▸ hp)),k,nk,fun q hq x y tx ty near => ?_⟩
  rcases (hy q).mp hq with eq|eq
  · exact ln q eq x y tx ty (Near.mono near sn)
  · subst q
    exact lm x y tx ty (Near.mono near sm)

theorem table (h : Models s) (cut : Cut s N n Q) (F : M) : ∃ P, Table s N F Q P := by
  obtain ⟨D,sel⟩ := selections h N
  obtain ⟨B,hB⟩ := pairBox h D F
  obtain ⟨P,hP⟩ : ∃ P, ∀ z, s.mem z P ↔ s.mem z B ∧
      ∃ f A x, z = s.pair f A ∧ Graph s Q f x ∧ s.mem x A := by separate_fo h
  refine ⟨P,fun f x A tf ex ha => ⟨?_,?_⟩⟩
  · intro e
    obtain ⟨_,g,C,y,eq,ey,hy⟩ := (hP _).mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact Cut.unique cut tf ey ex ▸ hy
  · intro hx
    exact (hP _).mpr ⟨hB _ _ ((sel _).mpr tf) ha,f,A,x,rfl,ex,hx⟩

theorem finite_events (h : Models s) (onat : Omega s N) (idx : Index s N I)
    (hf : Finite s F) (ev : Events s I F) : ∃ x, s.mem x I ∧ Stable s N F x := by
  obtain ⟨n,nn,rad⟩ := radius_bound h hf ev
  obtain ⟨Q,cut⟩ := cut_exists h onat idx nn
  obtain ⟨P,hP⟩ := table h cut F
  obtain ⟨t,nt,loc⟩ := cut.2.1 _ nn
  have lP : Ramsey.Local s N F t P := by
    intro f g tf tg pf A ha
    obtain ⟨x,tx,hx⟩ := cut.1 _ tf
    obtain ⟨y,ty,hy⟩ := cut.1 _ tg
    have ex := (hx _).mpr rfl
    have ey := (hy _).mpr rfl
    have near := loc f g x y tf tg ex ey pf
    exact (hP f x A tf ex ha).trans ((rad _ ha x y ((idx _).mpr tx)
      ((idx _).mpr ty) near).trans (hP g y A tg ey ha).symm)
  obtain ⟨f,g,tf,tg,fg,same⟩ := tests h N F t P onat hf nt lP
  obtain ⟨x,tx,hx⟩ := cut.1 _ tf
  obtain ⟨y,ty,hy⟩ := cut.1 _ tg
  have ex := (hx _).mpr rfl
  have ey := (hy _).mpr rfl
  refine ⟨x,(idx _).mpr tx,fun z A tz xz ha => ?_⟩
  have cp := cut.2.2 f g x y z tf tg fg ex ey tz xz
  have yz := rad _ ha z y ((idx _).mpr tz) ((idx _).mpr ty) (Coupled.near cp)
  exact (hP f x A tf ex ha).symm.trans ((same _ ha).trans ((hP g y A tg ey ha).trans yz.symm))

def Generated (s : Str M) (N I A : M) :=
  Sub s A I ∧ ∃ F, Finite s F ∧ Events s I F ∧
    ∀ x, s.mem x I → Stable s N F x → s.mem x A

theorem Stable.restrict (fg : Sub s F G) (sg : Stable s N G x) : Stable s N F x :=
  fun y A ty xy ha => sg y A ty xy (fg _ ha)

theorem proper (h : Models s) (onat : Omega s N) (idx : Index s N I) :
    ∃ V, Proper s I V ∧ ∀ A, s.mem A V ↔ Generated s N I A := by
  obtain ⟨W,hW⟩ := h.power I
  obtain ⟨V,hV⟩ : ∃ V, ∀ A, s.mem A V ↔ s.mem A W ∧ Generated s N I A := by
    separate_fo h
  have gen (A) : s.mem A V ↔ Generated s N I A :=
    (hV A).trans ⟨And.right,fun ga => ⟨(hW _).mpr ga.1,ga⟩⟩
  refine ⟨V,⟨?_,fun A ha => ((gen A).mp ha).1,?_,?_,?_⟩,gen⟩
  · exact (gen _).mpr ⟨fun _ => id,s.zero,finite_empty s,
      fun p e => (h.empty p e).elim,fun _ hf _ => hf⟩
  · intro A ha
    obtain ⟨_,F,hf,ev,cover⟩ := (gen _).mp ha
    obtain ⟨x,hx,sx⟩ := finite_events h onat idx hf ev
    exact ⟨x,cover x hx sx⟩
  · intro A B ha ab bi
    obtain ⟨_,F,hf,ev,cover⟩ := (gen _).mp ha
    exact (gen _).mpr ⟨bi,F,hf,ev,fun x xi sx => ab x (cover x xi sx)⟩
  · intro A B ha hb
    obtain ⟨ai,F,hf,ef,cA⟩ := (gen _).mp ha
    obtain ⟨_,G,hg,eg,cB⟩ := (gen _).mp hb
    obtain ⟨Z,hZ⟩ := h.binUnion F G
    obtain ⟨C,hC⟩ := intersection h A B
    have ca : Sub s C A := fun _ e => ((hC _).mp e).1
    have cb : Sub s C B := fun _ e => ((hC _).mp e).2
    refine ⟨C,(gen _).mpr ⟨fun x e => ai _ (ca x e),Z,Finite.union h hf hg hZ,
      fun z e => ((hZ _).mp e).elim (ef z) (eg z),?_⟩,ca,cb⟩
    intro x xi sx
    exact (hC _).mpr ⟨cA x xi (Stable.restrict (fun _ e => (hZ _).mpr (.inl e)) sx),
      cB x xi (Stable.restrict (fun _ e => (hZ _).mpr (.inr e)) sx)⟩

theorem ultra (h : Models s) (onat : Omega s N) (idx : Index s N I) :
    ∃ U, IsUltra s I U ∧ ∀ A n, Num s n → Radius s I n A →
      ∃ B, s.mem B U ∧ ∀ x y, s.mem x B → Point s N y → Step s N x y →
        (s.mem x A ↔ s.mem y A) := by
  obtain ⟨V,pv,gen⟩ := proper h onat idx
  obtain ⟨U,hu,vu⟩ := Ultra.extend h I V pv
  refine ⟨U,hu,fun A n nn rad => ?_⟩
  obtain ⟨F,hF⟩ := h.adjoin s.zero A
  have ev : Events s I F := by
    intro C hc
    rcases (hF _).mp hc with e|e
    · exact (h.empty _ e).elim
    · subst C
      exact ⟨n,nn,rad⟩
  obtain ⟨B,hB⟩ : ∃ B, ∀ x, s.mem x B ↔ s.mem x I ∧ Stable s N F x := by separate_fo h
  have bv := (gen B).mpr ⟨fun _ e => ((hB _).mp e).1,F,Finite.adjoin (finite_empty s) hF,
    ev,fun _ xi sx => (hB _).mpr ⟨xi,sx⟩⟩
  exact ⟨B,vu _ bv,fun x y e ty xy => ((hB _).mp e).2 y A ty xy ((hF _).mpr (.inr rfl))⟩

end ZF.Stream
