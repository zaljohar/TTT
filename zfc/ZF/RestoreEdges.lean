import ZF.RestoreBase

/-! Choose a single relation for each interval before any selection or
length is specified. At the bottom use the predecessor of the upper
label. All choices are made by one application of choice to a family
bounded by the double power set of a box for W × W. -/
namespace ZF.Restore
open Stage Tower Orbit Code
variable {M : Type} (s : Str M)

def Lower (a b i : M) := (a ≠ s.zero ∧ i = a) ∨ (a = s.zero ∧ Succ s i b)
def Usable (i b : M) := Num s i ∧ Num s b ∧ s.mem i b ∧ (i ≠ s.zero ∨ Succ s i b)

def Chosen (P c W G S L i b t : M) :=
  ∃ D, (∀ e, s.mem e D ↔ s.mem e P ∧ Interval s W G S L i b e) ∧ Graph s c D t

def Edges (f W G S L E : M) :=
  ∀ a b i l m, Num s a → Num s b → s.mem a b → Lower s a b i →
    Graph s f a l → Graph s f b m →
    ∃ t, Interval s W G S L i b t ∧
      ∀ x y, s.mem x W → s.mem y W → (Iter.edge s E l m x y ↔ Graph s t x y)

variable {s} {W G S L f H b E i a d : M}

lemma lowerUnique (h : Models s) {j : M} (hi : Lower s a d i) (hj : Lower s a d j) :
    i = j := by
  rcases hi with ⟨ha,rfl⟩|⟨ha,si⟩ <;> rcases hj with ⟨hb,rfl⟩|⟨hb,sj⟩
  · rfl
  · exact (ha hb).elim
  · exact (hb ha).elim
  · exact succInj h si sj

lemma lowerExists (h : Models s) (nd : Num s d) (ad : s.mem a d) :
    ∃ i, Lower s a d i := by
  by_cases hz : a = s.zero
  · rcases Ray.splitNum h nd with e|⟨i,_,si⟩
    · exact (h.empty a (e ▸ ad)).elim
    exact ⟨i,.inr ⟨hz,si⟩⟩
  · exact ⟨a,.inl ⟨hz,rfl⟩⟩

lemma usable (h : Models s) (nd : Num s d) (ad : s.mem a d) (lo : Lower s a d i) :
    Usable s i d := by
  rcases lo with ⟨ha,rfl⟩|⟨_,si⟩
  · exact ⟨Ray.numLt h nd ad,nd,ad,.inl ha⟩
  · exact ⟨Ray.numLt h nd (succMem si),nd,succMem si,.inr si⟩

lemma choices (h : Models s) (net : Network s W G S L) :
    ∃ P c, ∀ i j, Usable s i j → ∃ t, Interval s W G S L i j t ∧
      ∀ z, Chosen s P c W G S L i j z ↔ z = t := by
  obtain ⟨R,hR⟩ := TreeRec.pairBox h W W
  obtain ⟨P,hP⟩ := h.power R
  obtain ⟨Q,hQ⟩ := h.power P
  obtain ⟨c,hc⟩ := h.choice Q
  refine ⟨P,c,?_⟩
  rintro i j ⟨ni,nj,ij,ok⟩
  obtain ⟨D,hD⟩ : ∃ D, ∀ t, s.mem t D ↔ s.mem t P ∧ Interval s W G S L i j t := by separate_fo h
  obtain ⟨u,hu⟩ := net.2.2.2 _ _ ni nj ij ok
  obtain ⟨v,hv⟩ : ∃ v, ∀ z, s.mem z v ↔ s.mem z R ∧ s.mem z u := by separate_fo h
  have iv : Interval s W G S L i j v := by
    intro Z C q node
    obtain ⟨X,A,p,Y,B,e,hx,nx,iso,sq⟩ := hu _ _ _ node
    refine ⟨X,A,p,Y,B,e,hx,nx,iso,?_⟩
    intro x y r d z xW yW hr hd hz xr yz dz
    exact ((hv _).trans (and_iff_right (hR _ _ xW yW))).trans
      (sq _ _ _ _ _ xW yW hr hd hz xr yz dz)
  have vd := (hD _).mpr ⟨(hP _).mpr (fun _ e => ((hv _).mp e).1),iv⟩
  obtain ⟨t,ht,ut⟩ := hc D ((hQ _).mpr (fun _ e => ((hD _).mp e).1)) ⟨v,vd⟩
  refine ⟨t,((hD _).mp ht).2,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨D',hd',e⟩
    have eq : D' = D := h.ext (fun x => (hd' x).trans (hD x).symm)
    exact (ut _).mp (eq ▸ e)
  · rintro rfl
    exact ⟨D,hD,(ut _).mpr rfl⟩

set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

theorem edges (h : Models s) (sy : Syntax s (store s b) H) (iso : Ranks.Iso s b f)
    (net : Network s W G S L) : ∃ E, Edges s f W G S L E := by
  obtain ⟨P,c,hc⟩ := choices h net
  obtain ⟨X,hX⟩ := TreeRec.pairBox h H H
  obtain ⟨Y,hY⟩ := TreeRec.pairBox h W W
  obtain ⟨Z,hZ⟩ := TreeRec.pairBox h X Y
  obtain ⟨E,hE⟩ : ∃ E, ∀ z, s.mem z E ↔ s.mem z Z ∧
      ∃ a b i l m x y t, z = s.pair (s.pair l m) (s.pair x y) ∧
        Num s a ∧ Num s b ∧ Graph s f a l ∧ Graph s f b m ∧ Lower s a b i ∧
        Chosen s P c W G S L i b t ∧ Graph s t x y := by separate_fo h
  refine ⟨E,?_⟩
  intro a d i l m na nd ad lo al dm
  obtain ⟨t,ht,ut⟩ := hc i d (usable h nd ad lo)
  refine ⟨t,ht,?_⟩
  intro x y hx hy
  refine (hE _).trans ⟨?_,?_⟩
  · rintro ⟨_,a',d',i',_,_,_,_,t',eq,na',nd',al',dm',lo',cht,xy⟩
    obtain ⟨e1,e2⟩ := h.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e1
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e2
    obtain rfl := (iso.2.2.2 _ _ _ _ na na' al al').1.mpr rfl
    obtain rfl := (iso.2.2.2 _ _ _ _ nd nd' dm dm').1.mpr rfl
    obtain rfl := lowerUnique h lo lo'
    obtain rfl := (ut _).mp cht
    exact xy
  · have hl := sy.2.2.2.2.1 l (iso.2.1 _ _ na al)
    have hm := sy.2.2.2.2.1 m (iso.2.1 _ _ nd dm)
    exact fun xy => ⟨hZ _ _ (hX _ _ hl hm) (hY _ _ hx hy),a,d,i,l,m,x,y,t,
      rfl,na,nd,al,dm,lo,(ut _).mpr rfl,xy⟩

end ZF.Restore
