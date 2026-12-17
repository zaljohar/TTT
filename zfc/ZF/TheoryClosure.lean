import ZF.Separate

/-!
# Internal finite trees

In *every* model of ZFC, build the least set containing the empty set
and closed under Kuratowski pairing. The natural indices of the construction
belong to that model. No assumption about their external well-foundedness
occurs. All the predicates used for induction and replacement are reified
in the object language.
-/
namespace ZF
namespace Models
variable {M : Type} {s : Str M}

theorem binUnion (h : Models s) (x y : M) :
    ∃ z, ∀ t, s.mem t z ↔ s.mem t x ∨ s.mem t y := by
  obtain ⟨p,hp⟩ := h.pairing x y
  obtain ⟨z,hz⟩ := h.union p
  refine ⟨z,fun t => (hz t).trans ?_⟩
  constructor
  · rintro ⟨a,ha,ht⟩
    rcases (hp a).mp ha with rfl|rfl
    · exact .inl ht
    · exact .inr ht
  · rintro (hx|hy)
    · exact ⟨x,(hp x).mpr (.inl rfl),hx⟩
    · exact ⟨y,(hp y).mpr (.inr rfl),hy⟩

theorem adjoin (h : Models s) (x a : M) :
    ∃ z, ∀ t, s.mem t z ↔ s.mem t x ∨ t = a := by
  obtain ⟨p,hp⟩ := h.pairing a a
  obtain ⟨z,hz⟩ := h.binUnion x p
  exact ⟨z,fun t => by simp [hz,hp]⟩

theorem mem_irrefl (h : Models s) (x : M) : ¬ s.mem x x := by
  obtain ⟨p,hp⟩ := h.pairing x x
  have hx := (hp x).mpr (.inl rfl)
  obtain ⟨y,hy,hm⟩ := h.foundation p ⟨x,hx⟩
  have he : y = x := ((hp y).mp hy).elim id id
  subst y
  exact fun hxx => hm x hxx hx

end Models

namespace Stage
open Function
variable {M : Type} (s : Str M)

def Succ (n k : M) := ∀ t, s.mem t k ↔ s.mem t n ∨ t = n
def Ind (A : M) := s.mem s.zero A ∧ ∀ n, s.mem n A → ∃ k, s.mem k A ∧ Succ s n k
def Num (n : M) := ∀ A, Ind s A → s.mem n A
def Up (n i : M) := i = n ∨ s.mem i n
def Tr (n : M) := ∀ i j, s.mem i n → s.mem j i → s.mem j n
def Next (n : M) := ∀ i k, s.mem i n → Succ s i k → Up s n k

def Keep (x a : M) :=
  s.mem a x ∨ ∃ u v, s.mem u x ∧ s.mem v x ∧ a = s.pair u v
def Graph (f i x : M) := s.mem (s.pair i x) f

/-- Level i contains zero, every element of each earlier level, and
the pairs of elements from any one earlier level. -/
def Level (f i x : M) :=
  (∀ z, Graph s f i z ↔ z = x) ∧
  ∀ a, s.mem a x ↔ a = s.zero ∨
    ∃ j, s.mem j i ∧ ∃ y, Graph s f j y ∧ Keep s y a
def Hist (n f : M) := ∀ i, Up s n i → ∃ x, Level s f i x
def Agrees (n : M) :=
  ∀ f g, Hist s n f → Hist s n g → ∀ i x, Up s n i → Graph s f i x → Graph s g i x
def Good (n : M) := Tr s n ∧ Up s n s.zero ∧ Next s n ∧ (∃ f, Hist s n f) ∧ Agrees s n
def Value (n x : M) := ∃ f, Hist s n f ∧ Graph s f n x

variable {s}

theorem succEq (h : Models s) {i k l : M} (hk : Succ s i k) (hl : Succ s i l) : k = l :=
  h.ext fun j => (hk j).trans (hl j).symm

theorem succMem {n k : M} (hk : Succ s n k) : s.mem n k :=
  (hk n).mpr (.inr rfl)

theorem numZero (s : Str M) : Num s s.zero := fun _ ha => ha.1

theorem succNum (h : Models s) {i k : M} (hi : Num s i) (hk : Succ s i k) : Num s k := by
  intro a ha
  obtain ⟨l,hl,he⟩ := ha.2 i (hi a ha)
  exact (succEq h he hk) ▸ hl

/-- Only formulas with a verified first-order representation are eligible
for induction over the model's numbers. Slot zero carries the index. -/
theorem numInd {r : Nat} {P : {X : Type} → Str X → (Nat → X) → Prop}
    (h : Models s) (q : Relation r P) (v : Nat → M)
    (hz : P s (update v 0 s.zero))
    (hs : ∀ n k, Succ s n k → P s (update v 0 n) → P s (update v 0 k))
    (n : M) (hn : Num s n) : P s (update v 0 n) := by
  obtain ⟨A,ha,hsA⟩ := h.infinity
  obtain ⟨B,hB⟩ := separate h q A v
  have hI : Ind s B := by
    refine ⟨(hB _).mpr ⟨ha,hz⟩,fun i hi => ?_⟩
    obtain ⟨hai,hpi⟩ := (hB _).mp hi
    obtain ⟨k,hak,hk⟩ := hsA i hai
    exact ⟨k,(hB _).mpr ⟨hak,hs i k hk hpi⟩,hk⟩
  exact ((hB n).mp (hn B hI)).2

theorem strip {n k i : M} (ht : Tr s n) (hi : Up s n i) (hk : s.mem k i) :
    s.mem k n := by
  rcases hi with rfl|hi
  · exact hk
  · exact ht _ _ hi hk

theorem succTr {n k : M} (hk : Succ s n k) (ht : Tr s n) : Tr s k := by
  intro i j hi hj
  apply (hk j).mpr
  left
  exact strip ht ((hk i).mp hi).symm hj

theorem promote {n k i : M} (hk : Succ s n k) (hi : Up s n i) : s.mem i k :=
  (hk i).mpr hi.symm

theorem restrictHist {n k f : M} (hk : Succ s n k) (hf : Hist s k f) : Hist s n f :=
  fun i hi => hf i (.inr (promote hk hi))

theorem levelAt {n f i x : M} (hf : Hist s n f) (hi : Up s n i) (hx : Graph s f i x) :
    Level s f i x := by
  obtain ⟨y,hy⟩ := hf i hi
  have he := (hy.1 x).mp hx
  exact he.symm ▸ hy

theorem earlier {n f i x : M} (hf : Hist s n f) (hx : Graph s f n x) (hi : s.mem i n)
    {a y : M} (hy : Graph s f i y) (ha : Keep s y a) : s.mem a x :=
  ((levelAt hf (.inl rfl) hx).2 _).mpr (.inr ⟨i,hi,y,hy,ha⟩)

def keepQ : Relation 2 (fun {_} r v => v 0 = r.zero ∨ Keep r (v 1) (v 0)) := by reify_fo
def filterQ : Relation 2 (fun {_} r v => ¬ ∃ y, v 0 = r.pair (v 1) y) := by reify_fo

/-- The two power sets bound all Kuratowski pairs of elements of x. -/
theorem stepSet (h : Models s) (x : M) : ∃ y, ∀ a, s.mem a y ↔ a = s.zero ∨ Keep s x a := by
  obtain ⟨P,hP⟩ := h.power x
  obtain ⟨Q,hQ⟩ := h.power P
  obtain ⟨U,hU⟩ := h.binUnion x Q
  obtain ⟨W,hW⟩ := h.adjoin U s.zero
  obtain ⟨y,hy⟩ := separate h keepQ W (fun _ => x)
  refine ⟨y,fun a => (hy a).trans ?_⟩
  have bound : a = s.zero ∨ Keep s x a → s.mem a W := by
    rintro (rfl|ha|⟨u,v,hu,hv,rfl⟩)
    · exact (hW _).mpr (.inr rfl)
    · exact (hW _).mpr (.inl ((hU _).mpr (.inl ha)))
    · refine (hW _).mpr (.inl ((hU _).mpr (.inr ((hQ _).mpr ?_))))
      intro b hb
      apply (hP b).mpr
      intro z hz
      rcases (h.kap _ _ b).mp hb with hb|hb
      · rcases (hb z).mp hz with rfl | rfl <;> exact hu
      · rcases (hb z).mp hz with rfl | rfl
        · exact hu
        · exact hv
  exact ⟨And.right,fun e => ⟨bound e,e⟩⟩

theorem overwrite (h : Models s) (f k x : M) :
    ∃ g, (∀ y, Graph s g k y ↔ y = x) ∧
      ∀ i, i ≠ k → ∀ y, Graph s g i y ↔ Graph s f i y := by
  obtain ⟨B,hB⟩ := separate h filterQ f (fun _ => k)
  obtain ⟨g,hg⟩ := h.adjoin B (s.pair k x)
  have cut (t : M) : s.mem t B ↔ s.mem t f ∧ ¬ ∃ y, t = s.pair k y := hB t
  refine ⟨g,fun y => ?_,fun i hi y => ?_⟩
  · simp [Graph,hg,cut,h.pair_inj]
  · simp [Graph,hg,cut,h.pair_inj,hi]

theorem zeroGood (h : Models s) : Good s s.zero := by
  have ext0 {f x} (he : Level s f s.zero x) : ∀ a, s.mem a x ↔ a = s.zero := by
    intro a
    simp [he.2,h.empty]
  refine ⟨fun i _ hi => (h.empty i hi).elim,.inl rfl,fun i _ hi => (h.empty i hi).elim,?_,?_⟩
  · obtain ⟨x,hx⟩ := h.pairing s.zero s.zero
    obtain ⟨f,hf,_⟩ := overwrite h s.zero s.zero x
    refine ⟨f,fun i hi => ?_⟩
    rcases hi with rfl|hi
    · exact ⟨x,hf,fun a => by simp [hx,h.empty]⟩
    · exact (h.empty i hi).elim
  · intro f g hf hg i x hi hx
    rcases hi with rfl|hi
    · obtain ⟨y,hy⟩ := hg s.zero (.inl rfl)
      exact (hy.1 x).mpr (h.ext fun a =>
        (ext0 (levelAt hf (.inl rfl) hx) a).trans (ext0 hy a).symm)
    · exact (h.empty i hi).elim

theorem nextHist (h : Models s) {n k f : M} (ht : Tr s n) (hk : Succ s n k)
    (hf : Hist s n f) : ∃ g, Hist s k g := by
  obtain ⟨x,hx⟩ := hf n (.inl rfl)
  have fx : Graph s f n x := (hx.1 x).mpr rfl
  obtain ⟨y,hy⟩ := stepSet h x
  obtain ⟨g,hg,hold⟩ := overwrite h f k y
  have he : ∀ i, Up s n i → ∀ z, Graph s g i z ↔ Graph s f i z := by
    intro i hi
    apply hold i
    intro e
    have hmem := promote hk hi
    rw [e] at hmem
    exact h.mem_irrefl k hmem
  refine ⟨g,fun i hi => ?_⟩
  rcases hi with rfl|hi
  · refine ⟨y,hg,fun a => (hy a).trans ?_⟩
    apply or_congr Iff.rfl
    refine ⟨fun ha => ⟨n,succMem hk,x,(he n (.inl rfl) x).mpr fx,ha⟩,?_⟩
    rintro ⟨j,hj,z,hz,ha⟩
    have hzf := (he j ((hk j).mp hj).symm z).mp hz
    rcases (hk j).mp hj with hji|rfl
    · exact .inl (earlier hf fx hji hzf ha)
    · exact (hx.1 z).mp hzf ▸ ha
  · have hi' := ((hk i).mp hi).symm
    obtain ⟨z,hz⟩ := hf i hi'
    refine ⟨z,fun a => (he i hi' a).trans (hz.1 a),fun a => (hz.2 a).trans ?_⟩
    apply or_congr Iff.rfl
    apply exists_congr
    intro j
    apply and_congr_right
    intro hj
    exact exists_congr fun w => and_congr (he j (.inr (strip ht hi' hj)) w).symm Iff.rfl

theorem nextAgrees (h : Models s) {n k : M} (hk : Succ s n k)
    (ha : Agrees s n) : Agrees s k := by
  intro f g hf hg i x hi hx
  have hf' := restrictHist hk hf
  have hg' := restrictHist hk hg
  rcases hi with rfl|hi
  · have ex := levelAt hf (.inl rfl) hx
    obtain ⟨y,ey⟩ := hg _ (.inl rfl)
    apply (ey.1 x).mpr
    apply h.ext
    intro a
    rw [ex.2,ey.2]
    apply or_congr Iff.rfl
    apply exists_congr
    intro j
    apply and_congr_right
    intro hj
    have hj' := ((hk j).mp hj).symm
    apply exists_congr
    intro z
    exact and_congr ⟨ha f g hf' hg' j z hj',ha g f hg' hf' j z hj'⟩ Iff.rfl
  · exact ha f g hf' hg' i x ((hk i).mp hi).symm hx

theorem succGood (h : Models s) {n k : M} (hk : Succ s n k)
    (hn : Good s n) : Good s k := by
  obtain ⟨ht,hz,hs,⟨f,hf⟩,ha⟩ := hn
  refine ⟨succTr hk ht,.inr (promote hk hz),?_,nextHist h ht hk hf,nextAgrees h hk ha⟩
  intro i j hi hj
  rcases (hk i).mp hi with hi|rfl
  · exact .inr (promote hk (hs i j hi hj))
  · exact .inl (succEq h hj hk)

set_option maxHeartbeats 1500000 in
def goodQ : Relation 1 (fun {_} r v => Good r (v 0)) := by reify_fo

theorem numGood (h : Models s) {n : M} (hn : Num s n) : Good s n :=
  numInd h goodQ (fun _ => s.zero) (zeroGood h) (fun _ _ hk => succGood h hk) n hn

def comparableQ : Relation 2
    (fun {_} r v => Up r (v 1) (v 0) ∨ r.mem (v 1) (v 0)) := by reify_fo

theorem comparable (h : Models s) {m n : M} (hm : Num s m) (hn : Num s n) :
    Up s n m ∨ s.mem n m := by
  obtain ⟨_,hz,hs,_⟩ := numGood h hn
  have step (i j : M) (he : Succ s i j) (hi : Up s n i ∨ s.mem n i) :
      Up s n j ∨ s.mem n j := by
    rcases hi with (rfl|hi)|hi
    · exact .inr (succMem he)
    · exact .inl (hs i j hi he)
    · exact .inr ((he n).mpr (.inl hi))
  exact numInd h comparableQ (fun _ => n) (.inl hz) step m hm

theorem uniqueValue (h : Models s) {n : M} (hn : Num s n) : ∃! x, Value s n x := by
  obtain ⟨_,_,_,⟨f,hf⟩,ha⟩ := numGood h hn
  obtain ⟨x,hx⟩ := hf n (.inl rfl)
  refine ⟨x,⟨f,hf,(hx.1 x).mpr rfl⟩,?_⟩
  rintro y ⟨g,hg,hy⟩
  exact (hx.1 y).mp (ha g f hg hf n y (.inl rfl) hy)

theorem subHist {n f m : M} (ht : Tr s n) (hm : s.mem m n)
    (hf : Hist s n f) : Hist s m f := by
  intro i hi
  rcases hi with rfl|hi
  · exact hf _ (.inr hm)
  · exact hf i (.inr (ht m i hm hi))

theorem grow (h : Models s) {n m x y a : M}
    (hn : Num s n) (hm : Num s m) (he : s.mem m n)
    (hx : Value s n x) (hy : Value s m y) (ha : Keep s y a) : s.mem a x := by
  obtain ⟨f,hf,fx⟩ := hx
  obtain ⟨z,hz⟩ := hf m (.inr he)
  have fz := (hz.1 z).mpr rfl
  have ey : z = y := (uniqueValue h hm).unique
    ⟨f,subHist (numGood h hn).1 he hf,fz⟩ hy
  subst z
  exact earlier hf fx he fz ha

def numQ : Relation 1 (fun {_} r v => Num r (v 0)) := by reify_fo
def valueQ : Relation 2 (fun {_} r v => Value r (v 0) (v 1)) := by reify_fo

/-- A single set ranging over all levels indexed by the *internal*
natural numbers, by Separation followed by Replacement. -/
theorem stages (h : Models s) :
    ∃ H, ∀ a, s.mem a H ↔ ∃ n x, Num s n ∧ Value s n x ∧ s.mem a x := by
  obtain ⟨A,hA⟩ : ∃ A, Ind s A := h.infinity
  obtain ⟨N,hN⟩ := separate h numQ A (fun _ => s.zero)
  have eq (i : M) : s.mem i N ↔ Num s i :=
    (hN i).trans ⟨And.right,fun hi => ⟨hi A hA,hi⟩⟩
  obtain ⟨B,hB⟩ := replaceImage h valueQ N (fun _ => s.zero)
    (fun i hi => uniqueValue h ((eq i).mp hi))
  have im (x : M) : s.mem x B ↔ ∃ i, Num s i ∧ Value s i x :=
    (hB x).trans (exists_congr fun i => and_congr (eq i) Iff.rfl)
  obtain ⟨H,hH⟩ := h.union B
  refine ⟨H,fun a => (hH a).trans ?_⟩
  constructor
  · rintro ⟨x,hx,ha⟩
    obtain ⟨n,hn,hv⟩ := (im _).mp hx
    exact ⟨n,x,hn,hv,ha⟩
  · rintro ⟨n,x,hn,hv,ha⟩
    exact ⟨x,(im x).mpr ⟨n,hn,hv⟩,ha⟩

theorem stagesClosed (h : Models s) :
    ∃ H, s.mem s.zero H ∧ (∀ u v, s.mem u H → s.mem v H → s.mem (s.pair u v) H) := by
  obtain ⟨H,hH⟩ := stages h
  have next {n x a : M} (hn : Num s n) (hx : Value s n x) (ha : Keep s x a) :
      s.mem a H := by
    obtain ⟨k,hk⟩ := h.adjoin n n
    have nk := succNum h hn hk
    obtain ⟨y,hy,_⟩ := uniqueValue h nk
    exact (hH a).mpr ⟨k,y,nk,hy,grow h nk hn (succMem hk) hy hx ha⟩
  refine ⟨H,?_,?_⟩
  · obtain ⟨x,hx,_⟩ := uniqueValue h (numZero s)
    refine (hH _).mpr ⟨s.zero,x,numZero s,hx,?_⟩
    obtain ⟨f,hf,fx⟩ := hx
    exact ((levelAt hf (.inl rfl) fx).2 _).mpr (.inl rfl)
  · intro u v hu hv
    obtain ⟨n,x,hn,hx,hux⟩ := (hH u).mp hu
    obtain ⟨m,y,hm,hy,hvy⟩ := (hH v).mp hv
    rcases comparable h hm hn with (rfl|hmn)|hnm
    · have e := (uniqueValue h hm).unique hy hx
      subst y
      exact next hm hx (.inr ⟨u,v,hux,hvy,rfl⟩)
    · exact next hn hx (.inr ⟨u,v,hux,grow h hn hm hmn hx hy (.inl hvy),rfl⟩)
    · exact next hm hy (.inr ⟨u,v,grow h hm hn hnm hy hx (.inl hux),hvy,rfl⟩)

def PairInd (s : Str M) (H : M) :=
  s.mem s.zero H ∧ ∀ u v, s.mem u H → s.mem v H → s.mem (s.pair u v) H

def minimalQ : Relation 1 (fun {_} r v => ∀ B, PairInd r B → r.mem (v 0) B) := by reify_fo
def decompQ : Relation 2 (fun {_} r v => v 0 = r.zero ∨
    ∃ x y, r.mem x (v 1) ∧ r.mem y (v 1) ∧ v 0 = r.pair x y) := by reify_fo

end Stage

namespace Models
open Stage
variable {M : Type} {s : Str M}

theorem pairClosed (h : Models s) :
    ∃ H, s.mem s.zero H ∧ ∀ u v, s.mem u H → s.mem v H → s.mem (s.pair u v) H :=
  stagesClosed h

/-- The intersection of all internally available pair-closed sets containing
zero exists in the model. It is also closed under pair decomposition. -/
theorem pairClosure (h : Models s) :
    ∃ A, s.mem s.zero A ∧
      (∀ x y, s.mem x A → s.mem y A → s.mem (s.pair x y) A) ∧
      (∀ x y, s.mem (s.pair x y) A → s.mem x A ∧ s.mem y A) ∧
      (∀ B, s.mem s.zero B → (∀ x y, s.mem x B → s.mem y B → s.mem (s.pair x y) B) →
        ∀ x, s.mem x A → s.mem x B) := by
  obtain ⟨H,hH⟩ : ∃ H, PairInd s H := h.pairClosed
  obtain ⟨A,hA⟩ := separate h minimalQ H (fun _ => s.zero)
  have eq (a : M) : s.mem a A ↔ ∀ B, PairInd s B → s.mem a B :=
    (hA a).trans ⟨And.right,fun ha => ⟨ha H hH,ha⟩⟩
  have hz : s.mem s.zero A := (eq _).mpr fun _ hb => hb.1
  have hc : ∀ x y, s.mem x A → s.mem y A → s.mem (s.pair x y) A := by
    intro x y hx hy
    exact (eq _).mpr fun B hb => hb.2 x y ((eq x).mp hx B hb) ((eq y).mp hy B hb)
  refine ⟨A,hz,hc,?_,fun B h0 hp x hx => (eq x).mp hx B ⟨h0,hp⟩⟩
  obtain ⟨C,hC⟩ := separate h decompQ A (fun _ => A)
  have hc' (a : M) : s.mem a C ↔ s.mem a A ∧
      (a = s.zero ∨ ∃ u v, s.mem u A ∧ s.mem v A ∧ a = s.pair u v) := hC a
  have hi : PairInd s C := by
    refine ⟨(hc' _).mpr ⟨hz,.inl rfl⟩,fun u v hu hv => ?_⟩
    have hu' := ((hc' u).mp hu).1
    have hv' := ((hc' v).mp hv).1
    exact (hc' _).mpr ⟨hc u v hu' hv',.inr ⟨u,v,hu',hv',rfl⟩⟩
  intro x y hxy
  rcases ((hc' _).mp ((eq _).mp hxy C hi)).2 with he|⟨u,v,hu,hv,he⟩
  · exact (h.pair_ne_zero _ _ he).elim
  · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp he
    exact ⟨hu,hv⟩

end Models
end ZF
