import ZF.BethBase
namespace ZF.Beth
open Stage TreeRec
variable {M : Type} {s : Str M} {A B C D F L N X Y i j : M}

def Ascends (s : Str M) (F n : M) :=
  ∀ X, Graph s F n X → Tr s X ∧ ∀ m Y, s.mem m n → Graph s F m Y → Sub s Y X

theorem ascends (h : Models s) (ta : Tr s A) (it : Iterates s A (Ray.PowerStep s) F)
    (n : M) (nn : Num s n) : Ascends s F n := by
  obtain ⟨N,hn⟩ := numbers h
  obtain ⟨P,hp⟩ : ∃ P, ∀ i, s.mem i P ↔ s.mem i N ∧ Ascends s F i := by separate_fo h
  have ind : Ind s P := by
    refine ⟨(hp _).mpr ⟨(hn _).mpr (numZero s),?_⟩,?_⟩
    · intro X hx
      obtain rfl := (it.2.2.1 _).mp hx
      exact ⟨ta,fun _ _ h0 => (h.empty _ h0).elim⟩
    intro i hi
    obtain ⟨ine,ih⟩ := (hp i).mp hi
    have ni := (hn _).mp ine
    obtain ⟨j,sj⟩ := h.adjoin i i
    refine ⟨j,(hp _).mpr ⟨(hn _).mpr (succNum h ni sj),?_⟩,sj⟩
    intro Y jy
    obtain ⟨X,hx⟩ := it.2.1 _ ni
    have ix := (hx _).mpr rfl
    have pow := (it.2.2.2 _ _ _ _ ni sj ix).mp jy
    obtain ⟨tx,old⟩ := ih X ix
    have xy : Sub s X Y := fun a ha => (pow a).mpr (tx a · ha)
    refine ⟨fun a b ha hb => xy _ ((pow a).mp ha b hb),?_⟩
    intro m Z hm mz a az
    rcases (sj m).mp hm with mi|rfl
    · exact xy _ (old _ _ mi mz a az)
    · obtain rfl := (hx _).mp mz
      exact xy _ az
  exact ((hp n).mp (nn P ind)).2

theorem step_up (h : Models s) (it : Iterates s A (Ray.PowerStep s) F)
    (ni : Num s i) (ix : Graph s F i X) :
    ∃ j Y, Num s j ∧ Graph s F j Y ∧ ∀ a, s.mem a Y ↔ Sub s a X := by
  obtain ⟨j,sj⟩ := h.adjoin i i
  have nj := succNum h ni sj
  obtain ⟨Y,hy⟩ := it.2.1 _ nj
  have jy := (hy _).mpr rfl
  exact ⟨j,Y,nj,jy,(it.2.2.2 _ _ _ _ ni sj ix).mp jy⟩

def Levels (s : Str M) (F B : M) :=
  ∀ x, s.mem x B ↔ ∃ i X, Num s i ∧ Graph s F i X ∧ s.mem x X

theorem inside (h : Models s) (it : Iterates s A (Ray.PowerStep s) F)
    (lv : Levels s F B) (ni : Num s i) (ix : Graph s F i X) : s.mem X B := by
  obtain ⟨j,Y,nj,jy,p⟩ := step_up h it ni ix
  exact (lv _).mpr ⟨j,Y,nj,jy,(p _).mpr fun _ e => e⟩

theorem Block.start (bl : Block s A B) (h : Models s) : s.mem A B := by
  obtain ⟨F,it,lv⟩ := bl
  exact inside h it lv (numZero s) ((it.2.2.1 _).mpr rfl)

theorem Block.tr (bl : Block s A B) (h : Models s) (ta : Tr s A) : Tr s B := by
  obtain ⟨F,it,lv⟩ := bl
  intro x y hx hy
  obtain ⟨i,X,ni,ix,xx⟩ := (lv x).mp hx
  exact (lv y).mpr ⟨i,X,ni,ix,(ascends h ta it _ ni _ ix).1 _ _ xx hy⟩

theorem Block.closed (bl : Block s A B) (h : Models s) (ta : Tr s A) : Closed s B := by
  have tb := bl.tr h ta
  obtain ⟨F,it,lv⟩ := bl
  have hull {x y} (hx : s.mem x B) (hy : s.mem y B) :
      ∃ Z, s.mem Z B ∧ Tr s Z ∧ s.mem x Z ∧ s.mem y Z := by
    obtain ⟨i,X,ni,ix,xx⟩ := (lv x).mp hx
    obtain ⟨j,Y,nj,jy,yy⟩ := (lv y).mp hy
    obtain ⟨tx,ox⟩ := ascends h ta it _ ni _ ix
    obtain ⟨ty,oy⟩ := ascends h ta it _ nj _ jy
    rcases comparable h ni nj with (rfl|ij)|ji
    · obtain ⟨Z,hz⟩ := it.2.1 _ ni
      obtain rfl := ((hz _).mp ix).trans ((hz _).mp jy).symm
      exact ⟨X,inside h it lv ni ix,tx,xx,yy⟩
    · exact ⟨Y,inside h it lv nj jy,ty,oy i X ij ix _ xx,yy⟩
    · exact ⟨X,inside h it lv ni ix,tx,xx,ox j Y ji jy _ yy⟩
  have sub {X Y} (hx : s.mem X B) (yx : Sub s Y X) : s.mem Y B := by
    obtain ⟨i,P,ni,ip,xp⟩ := (lv X).mp hx
    obtain ⟨j,Q,nj,jq,pq⟩ := step_up h it ni ip
    exact (lv Y).mpr ⟨j,Q,nj,jq,(pq _).mpr (fun a ha =>
      (ascends h ta it _ ni _ ip).1 _ _ xp (yx _ ha))⟩
  have pow {X} (hx : s.mem X B) : ∃ P, s.mem P B ∧ ∀ z, s.mem z P ↔ Sub s z X := by
    obtain ⟨i,Z,ni,iz,xz⟩ := (lv X).mp hx
    obtain ⟨j,Y,nj,jy,zy⟩ := step_up h it ni iz
    obtain ⟨P,hp⟩ := h.power X
    refine ⟨P,sub (inside h it lv nj jy) ?_,hp⟩
    exact fun z hz => (zy _).mpr fun u hu =>
      (ascends h ta it _ ni _ iz).1 _ _ xz ((hp _).mp hz u hu)
  refine ⟨fun {_ _} => tb _ _,fun {_ _} => sub,fun {_} => pow,?_,fun {_ _} => hull⟩
  intro X Y hx hy
  obtain ⟨Z,hz,_,xz,yz⟩ := hull hx hy
  obtain ⟨P,ph,hp⟩ := pow hz
  apply sub ph
  intro p hh
  apply (hp p).mpr
  intro t ht
  rcases (h.kap X Y p).mp hh with e|e
  · rcases (e t).mp ht with rfl|rfl <;> exact xz
  · rcases (e t).mp ht with rfl|rfl
    · exact xz
    · exact yz

theorem Block.hered (bl : Block s D L) (h : Models s) (td : Tr s D) {x} (hx : s.mem x L) :
    Hereditary s D x := by
  obtain ⟨F,it,lv⟩ := bl
  obtain ⟨n,Y,nn,ny,xy⟩ := (lv x).mp hx
  obtain ⟨P,hp⟩ := pairBox h Y Y
  obtain ⟨f,hf⟩ : ∃ f, ∀ z, s.mem z f ↔ s.mem z P ∧ ∃ y, s.mem y Y ∧ z = s.pair y y := by
    separate_fo h
  have diag {a b} (e : Graph s f a b) : a = b := by
    obtain ⟨_,y,_,eq⟩ := (hf _).mp e
    obtain ⟨u,v⟩ := h.pair_inj.mp eq
    exact u.trans v.symm
  refine ⟨F,n,Y,Y,it,nn,ny,(ascends h td it _ nn _ ny).1,xy,f,?_,?_⟩
  · exact fun a ha => ⟨a,ha,(hf _).mpr ⟨hp _ _ ha ha,a,ha,rfl⟩⟩
  · intro a b u v _ _ _ _ au bv
    rw [diag au,diag bv]

theorem num_tr (h : Models s) (onat : Ray.Omega s N) : Tr s N :=
  fun _ _ ni ji => (onat _).mpr (Ray.numLt h ((onat _).mp ni) ji)

theorem four (h : Models s) (onat : Ray.Omega s N) : ∃ B C D L, Four s N B C D L := by
  obtain ⟨B,b⟩ := block h N
  obtain ⟨C,c⟩ := block h B
  obtain ⟨D,d⟩ := block h C
  obtain ⟨L,l⟩ := block h D
  exact ⟨B,C,D,L,onat,b,c,d,l⟩

theorem Four.closures (four : Four s N B C D L) (h : Models s) :
    Closed s B ∧ Closed s C ∧ Closed s D ∧ Closed s L := by
  obtain ⟨onat,b,c,d,l⟩ := four
  have tn := num_tr h onat
  have tb := b.tr h tn
  have tc := c.tr h tb
  exact ⟨b.closed h tn,c.closed h tb,d.closed h tc,l.closed h (d.tr h tc)⟩

theorem Four.hered (four : Four s N B C D L) (h : Models s)
    {x} (hx : s.mem x L) : Hereditary s D x := by
  have td := (four.closures h).2.2.1
  exact four.2.2.2.2.hered h (fun _ _ => td.trans) hx

end ZF.Beth
