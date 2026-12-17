import ZF.StabTests

/-!
Rigidification of a finite independent set. We use nested upward
neighbourhoods instead of comparing degrees. When a test is processed
a new vertex one level above it is joined to that test and every earlier
test of its colour. Earlier strict comparisons persist. The new test has
a strictly smaller upward neighbourhood than every earlier test of that
colour. Markers have no upward neighbours inside the constructed set.
-/
namespace ZF.Stab
open Stage Ray Tower
variable {M : Type} (s : Str M)

def Same (x y : M) := ∀ c, Col s x c ↔ Col s y c
def UpEdge (E x m : M) := Edge s E m x ∧ Above s x m
def Seen (E Z x : M) := ∃ m, s.mem m Z ∧ UpEdge s E x m
def Strict (E Z x y : M) :=
  (∀ m, s.mem m Z → UpEdge s E x m → UpEdge s E y m) ∧
  ∃ m, s.mem m Z ∧ UpEdge s E y m ∧ ¬UpEdge s E x m

def Marked (E F Z : M) :=
  (∀ x, s.mem x Z → (Seen s E Z x ↔ s.mem x F)) ∧
  ∀ x y, s.mem x F → s.mem y F → Same s x y → x ≠ y →
    Strict s E Z x y ∨ Strict s E Z y x

variable {s} {N L C R J W E U T F B Z x y m P : M}

lemma Same.symm (e : Same s x y) : Same s y x := fun _ => (e _).symm
lemma Same.trans {z : M} (e : Same s x y) (f : Same s y z) : Same s x z :=
  fun _ => (e _).trans (f _)

lemma Above.no_back (a : Above s x y) (h : Models s) : ¬Above s y x := by
  obtain ⟨i,k,l,px,kl,cy⟩ := a
  rintro ⟨j,l',k',py,lk,cx⟩
  obtain ⟨rfl,rfl⟩ := (show Position s y i l from ⟨_,cy,.inl rfl⟩).unique h py
  obtain ⟨_,rfl⟩ := px.unique h ⟨_,cx,.inl rfl⟩
  obtain ⟨p,hp⟩ := h.pairing k l
  obtain ⟨v,hv,hn⟩ := h.foundation p ⟨k,(hp _).mpr (.inl rfl)⟩
  rcases (hp _).mp hv with rfl|rfl
  · exact hn _ (succMem lk) ((hp _).mpr (.inr rfl))
  · exact hn _ (succMem kl) ((hp _).mpr (.inl rfl))

lemma fresh_mark (h : Models s) (b : Built s N L C R J W E)
    (t : Tail s W U) (fz : Tower.Fin s W Z) (xu : s.mem x U) (B : M) :
    ∃ m, s.mem m U ∧ ¬s.mem m Z ∧
      (∀ y, s.mem y Z → (UpEdge s E y m ↔ s.mem y B ∧ Same s y x)) ∧
      (∀ y, s.mem y Z → ¬UpEdge s E m y) := by
  obtain ⟨i,k,ni,nk,c,hc,ac⟩ := b.position (t.1 _ xu)
  obtain ⟨l,kl⟩ := h.adjoin k k
  obtain ⟨D,hd⟩ : ∃ D, ∀ z, s.mem z D ↔ s.mem z B ∧ Same s z x := by separate_fo h
  obtain ⟨m,mw,cm,mz,inc⟩ := freshPoint h b Z D _ fz (b.base ni (succNum h nk kl))
  have mu := t.2 _ _ i k l xu mw ⟨_,hc,ac⟩ ⟨_,cm,.inl rfl⟩ (.inr kl)
  have hit (y) (yz : s.mem y Z) : Edge s E m y ↔ s.mem y B ∧ Same s y x := by
    obtain ⟨_,_,_,_,d,cd,_⟩ := b.position (fz.1 _ yz)
    rw [inc y d yz cd,hd]
    refine ⟨And.right,fun e => ⟨?_,e⟩⟩
    obtain rfl := hc.unique h ((e.2 _).mp cd)
    exact ⟨i,l,k,.inl rfl,ac,.inr kl⟩
  have above (y) (ed : s.mem y B ∧ Same s y x) : Above s y m :=
    ⟨i,k,l,⟨_,(ed.2 _).mpr hc,ac⟩,kl,cm⟩
  exact ⟨m,mu,mz,fun y yz => ⟨fun e => (hit _ yz).mp e.1,
    fun e => ⟨(hit _ yz).mpr e,above _ e⟩⟩,fun y yz e =>
      (above _ ((hit _ yz).mp (edge_symm h b.edges e.1))).no_back h e.2⟩

lemma add_mark (h : Models s) (b : Built s N L C R J W E)
    (mark : Marked s E F Z) (bz : Tower.Sub s B Z) (ad : Adjoin s F x B)
    (nx : ¬s.mem x F) (mw : s.mem m W) (mz : ¬s.mem m Z)
    (hit : ∀ y, s.mem y Z → (UpEdge s E y m ↔ s.mem y B ∧ Same s y x))
    (back : ∀ y, s.mem y Z → ¬UpEdge s E m y)
    (ap : Adjoin s Z m P) : Marked s E B P := by
  have xb := (ad _).mpr (.inr rfl)
  have xz := bz _ xb
  have fb : Tower.Sub s F B := fun _ e => (ad _).mpr (.inl e)
  have zp : Tower.Sub s Z P := fun _ e => (ap _).mpr (.inl e)
  have ym (y) (yf : s.mem y F) : s.mem y Z := bz _ (fb _ yf)
  have first (y) (yf : s.mem y F) (sy : Same s y x) : Strict s E P x y := by
    obtain ⟨u,uz,yu⟩ := (mark.1 y (ym _ yf)).mpr yf
    have no (v) (vz : s.mem v Z) : ¬ UpEdge s E x v :=
      fun e => nx ((mark.1 x xz).mp ⟨v,vz,e⟩)
    refine ⟨?_,u,zp _ uz,yu,no _ uz⟩
    intro v vp xv
    rcases (ap _).mp vp with vz|rfl
    · exact (no _ vz xv).elim
    · exact (hit _ (ym _ yf)).mpr ⟨fb _ yf,sy⟩
  have old (u v) (uf : s.mem u F) (vf : s.mem v F) (eq : Same s u v)
      (st : Strict s E Z u v) : Strict s E P u v := by
    obtain ⟨le,w,wz,vw,nw⟩ := st
    refine ⟨?_,w,zp _ wz,vw,nw⟩
    intro a ap' ua
    rcases (ap _).mp ap' with az|rfl
    · exact le _ az ua
    · exact (hit _ (ym _ vf)).mpr
        ⟨fb _ vf,eq.symm.trans ((hit _ (ym _ uf)).mp ua).2⟩
  constructor
  · intro y yp
    constructor
    · rintro ⟨u,up,yu⟩
      rcases (ap _).mp yp with yz|rfl
      · rcases (ap _).mp up with uz|rfl
        · exact fb _ ((mark.1 y yz).mp ⟨u,uz,yu⟩)
        · exact ((hit _ yz).mp yu).1
      · rcases (ap _).mp up with uz|rfl
        · exact (back _ uz yu).elim
        · exact (noLoop h b mw yu.1).elim
    · intro yb
      rcases (ad _).mp yb with yf|rfl
      · obtain ⟨u,uz,yu⟩ := (mark.1 _ (ym _ yf)).mpr yf
        exact ⟨u,zp _ uz,yu⟩
      · exact ⟨_,(ap _).mpr (.inr rfl),(hit _ xz).mpr ⟨xb,fun _ => Iff.rfl⟩⟩
  · intro u v ub vb eq ne
    rcases (ad _).mp ub with uf|e <;> rcases (ad _).mp vb with vf|e'
    · exact (mark.2 _ _ uf vf eq ne).imp (old _ _ uf vf eq) (old _ _ vf uf eq.symm)
    · subst v
      exact .inr (first _ uf eq)
    · subst u
      exact .inl (first _ vf eq.symm)
    · exact (ne (e.trans e'.symm)).elim

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

lemma markers (h : Models s) (b : Built s N L C R J W E) (t : Tail s W U)
    (ft : Tower.Fin s W T) (tu : Tower.Sub s T U) (it : Independent s E T) :
    ∃ Z, Tower.Fin s W Z ∧ Tower.Sub s Z U ∧ Tower.Sub s T Z ∧ Marked s E T Z := by
  obtain ⟨P,hp⟩ := h.power W
  obtain ⟨I,hi⟩ : ∃ I, ∀ F, s.mem F I ↔ s.mem F P ∧
    (Tower.Sub s F T → ∃ Z, Tower.Fin s W Z ∧ Tower.Sub s Z U ∧
      Tower.Sub s T Z ∧ Marked s E F Z) := by separate_fo h
  suffices e : s.mem T I from ((hi _).mp e).2 (fun _ d => d)
  apply ft.2 I
  · refine (hi _).mpr ⟨(hp _).mpr (fin0 h W).1,fun _ =>
      ⟨T,ft,tu,fun _ e => e,?_,fun _ _ e => (h.empty _ e).elim⟩⟩
    intro x hx
    exact iff_of_false (fun ⟨_,hy,ed⟩ => it _ _ hy hx ed.1) (h.empty _)
  intro F x B fi xw ad
  obtain ⟨fp,ih⟩ := (hi _).mp fi
  refine (hi _).mpr ⟨(hp _).mpr ?_,?_⟩
  · intro z e
    rcases (ad _).mp e with d|rfl
    · exact (hp _).mp fp _ d
    · exact xw
  intro bt
  obtain ⟨Z,fz,zu,tz,mark⟩ := ih (fun _ e => bt _ ((ad _).mpr (.inl e)))
  by_cases xf : s.mem x F
  · have eq : B = F := h.ext fun y => ⟨fun e =>
      ((ad _).mp e).elim id (fun eq => eq.symm ▸ xf),fun e => (ad _).mpr (.inl e)⟩
    exact ⟨Z,fz,zu,tz,eq.symm ▸ mark⟩
  obtain ⟨m,mu,mz,hit,back⟩ := fresh_mark h b t fz (tu _ (bt _ ((ad _).mpr (.inr rfl)))) B
  obtain ⟨Z',ap⟩ := h.adjoin Z m
  have mw := t.1 _ mu
  exact ⟨Z',finIns fz mw ap,fun _ e =>
    ((ap _).mp e).elim (zu _) (fun eq => eq.symm ▸ mu),
    fun _ e => (ap _).mpr (.inl (tz _ e)),
    add_mark h b mark (fun _ e => tz _ (bt _ e)) ad xf mw mz hit back ap⟩

end ZF.Stab
