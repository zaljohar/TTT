import ZF.SupportBase

/-! The support for an atomic test refines two point stabilizers.
The action need only exist on a window covering the tested ranks. -/
namespace ZF.Code.Support
variable {M : Type} {s : Str M} {H b u a E G S A m v i j k l q T I : M}

lemma ActBij.equality {g : M} (p : ActBij s u A g k) {x y x' y' : M}
    (hx : s.mem x u) (hy : s.mem y u) (hx' : s.mem x' u) (hy' : s.mem y' u)
    (ax : Act s A g k x x') (ay : Act s A g k y y') : x = y ↔ x' = y' := by
  constructor
  · rintro rfl
    exact p.2.2.1 _ _ _ hx hx' hy' ax ay
  · rintro rfl
    exact p.2.2.2 _ _ _ hx hy hx' ax ay

lemma point_support (h : Models s) (sy : Syntax s (store s b) H)
    (full : FullAssignments s b u a) (hp : At s u E G S A k)
    (hi : (store s b).ap m i k) (hv : s.mem v a) :
    ∃ F, s.mem F S ∧ ∀ g w w' x y, s.mem g F → Near s b A g m v w w' →
      Get s w i x → Get s w' i y → Act s A g k x y := by
  have ok := (full v).mp hv
  have ni := (Shift.app sy hi).2.1
  obtain ⟨z,hz⟩ := ok.2.1 i ni
  obtain ⟨F,hF,fix⟩ := hp.2.1 z (ok.typed h hz).2
  refine ⟨F,hF,?_⟩
  intro g w w' x y hg near hx hy
  rcases near i k x y hi hx hy with ha|⟨rfl,hx'⟩
  · exact ha
  · obtain rfl := ok.2.2 i z x ni hz hx'
    exact fix _ hg

lemma atomic (h : Models s) (sy : Syntax s (store s b) H)
    (full : FullAssignments s b u a) (basis : Basis s G S)
    (pk : At s u E G S A k) (pl : At s u E G S A l)
    (hi : (store s b).ap m i k) (hj : (store s b).ap m j l)
    (R : M → M → Prop)
    (eval : ∀ w x y, s.mem w a → Get s w i x → Get s w j y → (Sat s T m w q ↔ R x y))
    (pres : ∀ g x y x' y', s.mem g G → s.mem x u → s.mem y u → s.mem x' u → s.mem y' u →
      Act s A g k x x' → Act s A g l y y' → (R x y ↔ R x' y')) :
    Stable s b a T S A m q := by
  intro base hb
  obtain ⟨F,hF,hfi⟩ := point_support h sy full pk hi hb
  obtain ⟨D,hD,hdj⟩ := point_support h sy full pl hj hb
  obtain ⟨B,hB,bf,bd⟩ := basis.2.2 F D hF hD
  refine ⟨B,hB,?_⟩
  intro g w w' hg hw hw' near
  have vw := (full w).mp hw
  have vw' := (full w').mp hw'
  have ni := (Shift.app sy hi).2.1
  have nj := (Shift.app sy hj).2.1
  obtain ⟨x,hx⟩ := vw.2.1 i ni
  obtain ⟨y,hy⟩ := vw.2.1 j nj
  obtain ⟨x',hx'⟩ := vw'.2.1 i ni
  obtain ⟨y',hy'⟩ := vw'.2.1 j nj
  have ax := hfi _ _ _ _ _ (bf _ hg) near hx hx'
  have ay := hdj _ _ _ _ _ (bd _ hg) near hy hy'
  exact (eval w x y hw hx hy).trans
    ((pres g x y x' y' (basis.2.1 B hB g hg) (vw.typed h hx).2 (vw.typed h hy).2
      (vw'.typed h hx').2 (vw'.typed h hy').2 ax ay).trans (eval w' x' y' hw' hx' hy').symm)

lemma local_bot (sy : Syntax s (store s b) H) (cover : Cover s b I)
    (eval : ∀ w, s.mem w a → ¬ Sat s T m w (o s)) :
    Local s b u a E T I m (o s) := by
  obtain ⟨K,hK,_⟩ := cover.1 _ (Shift.nz sy)
  refine ⟨K,hK,?_⟩
  intro J G S A _ _ frame v _
  obtain ⟨F,hF⟩ := frame.1.1
  exact ⟨F,hF,fun _ _ _ _ hw hw' _ => iff_of_false (eval _ hw) (eval _ hw')⟩

lemma local_eq (h : Models s) (sy : Syntax s (store s b) H)
    (full : FullAssignments s b u a) (cover : Cover s b I)
    (hi : (store s b).ap m i k) (hj : (store s b).ap m j k)
    (eval : ∀ w x y, s.mem w a → Get s w i x → Get s w j y → (Sat s T m w (eqF s i j) ↔ x = y)) :
    Local s b u a E T I m (eqF s i j) := by
  have nk := (Shift.app sy hi).2.2
  obtain ⟨K,hK,hk⟩ := cover.1 _ nk
  refine ⟨K,hK,?_⟩
  intro J G S A _ sub frame
  have pk := frame.2 _ nk (sub _ hk)
  exact atomic h sy full frame.1 pk pk hi hj Eq eval
    (fun g _ _ _ _ hg => (pk.1 g hg).equality)

lemma local_mem (h : Models s) (sy : Syntax s (store s b) H)
    (full : FullAssignments s b u a) (cover : Cover s b I)
    (hi : (store s b).ap m i k) (hj : (store s b).ap m j (su s k))
    (eval : ∀ w x y, s.mem w a → Get s w i x → Get s w j y →
      (Sat s T m w (memF s i j) ↔ Edge s E k x y)) :
    Local s b u a E T I m (memF s i j) := by
  have nk := (Shift.app sy hi).2.2
  have nl := (Shift.app sy hj).2.2
  obtain ⟨K,hK,hk⟩ := cover.1 _ nk
  obtain ⟨L,hL,hl⟩ := cover.1 _ nl
  obtain ⟨W,hW,sk,sl⟩ := cover.2 K L hK hL
  refine ⟨W,hW,?_⟩
  intro J G S A _ sub frame
  have pk := frame.2 _ nk (sub _ (sk _ hk))
  have pl := frame.2 _ nl (sub _ (sl _ hl))
  exact atomic h sy full frame.1 pk pl hi hj (Edge s E k) eval pk.2.2.1

end ZF.Code.Support
