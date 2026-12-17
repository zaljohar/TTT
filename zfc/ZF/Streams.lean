import ZF.StreamMaps

/-! Existence of the cylinder index system, including the local
shift-invariance of decisions and all required projection laws. -/
namespace ZF.Stream
open Stage Ramsey TreeRec Ultra Product
variable {M : Type} {s : Str M} {N n I G J S D A T x y f g : M}

def Future (s : Str M) (I T : M) :=
  ∀ x f, Graph s T x f ↔ s.mem x I ∧ ∃ p, x = s.pair p f

def FutureDomain (s : Str M) (I T : M) :=
  ∀ z, s.mem z T → ∃ x p f, z = s.pair x f ∧ s.mem x I ∧ x = s.pair p f

theorem futureBound (h : Models s) (idx : Index s N I) :
    ∃ T, FutureDomain s I T ∧ Future s I T ∧ FunctionOn s I T := by
  obtain ⟨F,sel⟩ := selections h N
  obtain ⟨B,hB⟩ := pairBox h I F
  obtain ⟨T,hT⟩ : ∃ T, ∀ z, s.mem z T ↔ s.mem z B ∧
      ∃ x p f, z = s.pair x f ∧ s.mem x I ∧ x = s.pair p f := by separate_fo h
  have spec : Future s I T := by
    intro x f
    constructor
    · intro e
      obtain ⟨_,y,p,g,eq,hy,ey⟩ := (hT _).mp e
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
      exact ⟨hy,p,ey⟩
    · rintro ⟨hx,p,rfl⟩
      have tf := (components h ((idx _).mp hx)).2
      exact (hT _).mpr ⟨hB _ _ hx ((sel _).mpr tf),_,p,f,rfl,hx,rfl⟩
  refine ⟨T,fun z hz => ((hT z).mp hz).2,spec,?_,?_⟩
  · intro x hx
    obtain ⟨p,f,eq,_⟩ := (idx _).mp hx
    exact ⟨f,(spec x f).mpr ⟨hx,p,eq⟩⟩
  · intro x f g _ ex ey
    obtain ⟨_,p,ep⟩ := (spec _ _).mp ex
    obtain ⟨_,q,eq⟩ := (spec _ _).mp ey
    exact (h.pair_inj.mp (ep.symm.trans eq)).2

theorem future (h : Models s) (idx : Index s N I) :
    ∃ T, Future s I T ∧ FunctionOn s I T := by
  obtain ⟨T,_,rest⟩ := futureBound h idx
  exact ⟨T,rest⟩

theorem invariant (h : Models s) (onat : Omega s N) (idx : Index s N I)
    (bg : Basic s N I G) (cs : Encoded s I S (Step s N)) :
    ∃ U, IsUltra s I U ∧ ∀ A, Cyl.LocalSet s I G A →
      (Large s U (fun i => s.mem i A) ↔ Large s U (fun i => ∃ j, Graph s S i j ∧ s.mem j A)) := by
  obtain ⟨U,u,stab⟩ := ultra h onat idx
  refine ⟨U,u,fun A loc => ?_⟩
  obtain ⟨n,nn,rad⟩ := Basic.radius h onat bg loc
  obtain ⟨B,hb,eq⟩ := stab A n nn rad
  have agree : Large s U (fun x => (s.mem x A ↔ ∃ y, Graph s S x y ∧ s.mem y A)) := by
    refine ⟨B,hb,fun x hx => ?_⟩
    have xi := u.1.2.1 _ hb _ hx
    constructor
    · intro ha
      obtain ⟨y,ty,xy⟩ := Step.total h onat ((idx _).mp xi)
      exact ⟨y,(Encoded.entry h cs).mpr ⟨xi,(idx _).mpr ty,xy⟩,(eq _ _ hx ty xy).mp ha⟩
    · rintro ⟨y,ey,hy⟩
      obtain ⟨_,yi,xy⟩ := (Encoded.entry h cs).mp ey
      exact (eq _ _ hx ((idx _).mp yi) xy).mpr hy
  exact ⟨fun e => Large.combine u.1 agree e (fun _ _ ih => ih.mp),
    fun e => Large.combine u.1 agree e (fun _ _ ih => ih.mpr)⟩

theorem indexedSystem (h : Models s) (onat : Omega s N) :
    ∃ I G U S D T, Index s N I ∧ Basic s N I G ∧ FutureDomain s I T ∧
      Cyl.System s N I G U S D T := by
  obtain ⟨I,idx⟩ := index h N
  obtain ⟨G,bg⟩ := basis h N I
  obtain ⟨S,cs,os⟩ := forward h onat idx bg
  obtain ⟨D,cd,od⟩ := backward h onat idx bg
  obtain ⟨U,hu,iv⟩ := invariant h onat idx bg cs
  obtain ⟨T,fd,ft,fn⟩ := futureBound h idx
  refine ⟨I,G,U,S,D,T,idx,bg,fd,Basic.base h onat bg,hu,os,od,?_,iv,fn,?_,?_,?_⟩
  · intro x y hx e
    obtain ⟨_,hy,xy⟩ := (Encoded.entry h cs).mp e
    exact (Encoded.entry h cd).mpr ⟨hy,hx,.inl xy⟩
  · intro x f hx ef
    obtain ⟨_,p,rfl⟩ := (ft _ _).mp ef
    exact (components h ((idx _).mp hx)).2
  · intro x y f g _ e ef eg
    obtain ⟨_,p,rfl⟩ := (ft _ _).mp ef
    obtain ⟨_,q,rfl⟩ := (ft _ _).mp eg
    obtain ⟨_,_,_,_,fg⟩ := Step.read h ((Encoded.entry h cs).mp e).2.2
    exact fg
  · intro k nk
    obtain ⟨m,sk⟩ := h.adjoin k k
    obtain ⟨J,cj⟩ := near_code h I m
    have nm := (onat _).mpr (succNum h ((onat _).mp nk) sk)
    refine ⟨J,(bg _).mpr ⟨m,nm,cj⟩,?_⟩
    intro x y f g a _ _ e ef eg
    obtain ⟨_,p,rfl⟩ := (ft _ _).mp ef
    obtain ⟨_,q,rfl⟩ := (ft _ _).mp eg
    exact (Near.read h ((Encoded.entry h cj).mp e).2.2).2 _ _ (succMem sk)

theorem system (h : Models s) (onat : Omega s N) :
    ∃ I G U S D T, Cyl.System s N I G U S D T := by
  obtain ⟨I,G,U,S,D,T,_,_,_,sys⟩ := indexedSystem h onat
  exact ⟨I,G,U,S,D,T,sys⟩

end ZF.Stream

namespace ZF.Cyl
variable {M : Type} {s : Str M}

theorem streams (h : Models s) : Streams s := fun _ onat => Stream.system h onat

set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
def streamsSentence : Sentence Streams := by reify_fo
theorem streams_closed : streamsSentence.form.Closed := by check_fo_closed
def StreamExistence := purify streamsSentence.form
theorem streams_pure_closed : PureForm StreamExistence ∧ StreamExistence.Closed :=
  ⟨purify_pure _,purify_closed streams_closed⟩

theorem pure_streams : Proves PureZFC StreamExistence := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ r h v
  exact (streamsSentence.correct r v).mpr (streams h)

end ZF.Cyl
