import ZF.GraphGroup

/-!
# Finite graph laws in the first-order development

The finiteness predicate is internal Kuratowski finiteness, as used for
the stabilizers of the supported towers. Times bound both the domain
and range of a finite partial isomorphism. Every finite legal incidence
test is realised by a fresh vertex of the prescribed colour.
-/
namespace ZF.Ray
open Stage
variable {M : Type} (s : Str M)

def Before (C F U n : M) :=
  ∀ x, s.mem x U → ∃ i, s.mem i n ∧ AtTime s C F i x

def FinPartial (W E f : M) :=
  (∀ z, s.mem z f → ∃ x y, z = s.pair x y ∧ s.mem x W ∧ s.mem y W ∧
    ∀ c, Col s x c ↔ Col s y c) ∧
  (∀ x y u v, Graph s f x y → Graph s f u v →
    (x=u ↔ y=v) ∧ (Edge s E x u ↔ Edge s E y v)) ∧
  ∃ U, Tower.Fin s W U ∧ ∀ x y, Graph s f x y → s.mem x U ∧ s.mem y U

def FinExtend (W E G : M) := ∀ f, FinPartial s W E f → ∃ g, s.mem g G ∧ Sub s f g

def Incidence (C W E : M) :=
  ∀ U D c, Tower.Fin s W U → s.mem c C →
    ∃ y, s.mem y W ∧ Col s y c ∧ ¬ s.mem y U ∧
      ∀ x d, s.mem x U → Col s x d → (Edge s E y x ↔ Allow s c d ∧ s.mem x D)

variable {s} {N B C F S W E G A U : M}

theorem finBound (h : Models s) (b : Built s N B C F S W E) (hu : Tower.Fin s W U) :
    ∃ n, Num s n ∧ Before s C F U n := by
  obtain ⟨P,hP⟩ := h.power W
  obtain ⟨L,hL⟩ : ∃ L, ∀ Z, s.mem Z L ↔ s.mem Z P ∧
      ∃ n, Num s n ∧ Before s C F Z n := by separate_fo h
  suffices ht : s.mem U L from ((hL _).mp ht).2
  apply hu.2 L
  · exact (hL _).mpr ⟨(hP _).mpr (Tower.fin0 h W).1,s.zero,numZero s,
      fun x hx => (h.empty x hx).elim⟩
  · intro Z x Y hZ hx ins
    obtain ⟨hz,n,hn,bd⟩ := (hL _).mp hZ
    obtain ⟨i,hi,ht⟩ := (b.vertices x).mp hx
    obtain ⟨k,nk,hk,ik⟩ := Extend.larger h hn ((b.omega i).mp hi)
    refine (hL _).mpr ⟨(hP _).mpr ?_,k,nk,?_⟩
    · intro t hy
      rcases (ins t).mp hy with he|rfl
      · exact (hP Z).mp hz _ he
      · exact hx
    · intro t hy
      rcases (ins t).mp hy with he|rfl
      · obtain ⟨j,hj,hj'⟩ := bd t he
        exact ⟨j,(numGood h nk).1 n j hk hj,hj'⟩
      · exact ⟨i,ik,ht⟩

theorem finiteExtension (h : Models s) (b : Built s N B C F S W E)
    (ag : Automorphisms s W E G A) : FinExtend s W E G := by
  intro f hf
  obtain ⟨U,hu,hb⟩ := hf.2.2
  obtain ⟨n,nn,bd⟩ := finBound h b hu
  obtain ⟨R,hr,ext⟩ := autos h b
  have iso : BoundedIso s C F W E R f := by
    refine ⟨?_,hf.2.1,n,nn,fun x y he => ⟨bd x (hb x y he).1,bd y (hb x y he).2⟩⟩
    intro t ht
    obtain ⟨x,y,rfl,hx,hy,ce⟩ := hf.1 t ht
    obtain ⟨_,_,_,_,c,hc,_⟩ := b.position hx
    exact ⟨x,y,rfl,hx,hy,c,c,hc,(ce c).mp hc,
      (hr c c).mpr ⟨hc.in_palette h b.vertices hx,rfl⟩⟩
  obtain ⟨g,hg,dom,ran⟩ := ext f iso
  refine ⟨g,(ag.1 g).mpr ⟨?_,dom,ran,hg.2.2.1⟩,hg.1⟩
  intro z hz
  obtain ⟨x,y,rfl,hx,hy,c,d,hc,hd,he⟩ := hg.2.1 z hz
  obtain rfl := ((hr c d).mp he).2
  exact ⟨x,y,rfl,hx,hy,fun e => ⟨fun hu => hc.unique h hu ▸ hd,
    fun hu => hd.unique h hu ▸ hc⟩⟩

theorem freshPoint (h : Models s) (b : Built s N B C F S W E) : Incidence s C W E := by
  intro U D c hu hc
  obtain ⟨i,ni,bd⟩ := finBound h b hu
  obtain ⟨X,hX⟩ := getAddr b.addresses ni
  have hx := b.spec i X ((b.omega i).mpr ni) hX
  obtain ⟨T,hT⟩ : ∃ T, ∀ x, s.mem x T ↔ s.mem x X ∧ s.mem x D := by separate_fo h
  have h0 := (hx _).mpr (.inl ((b.omega _).mpr (numZero s)))
  have hy := b.point ni hX hc h0 (show Sub s T X from fun x he => ((hT x).mp he).1)
  refine ⟨_,hy,⟨i,s.zero,T,rfl⟩,?_,?_⟩
  · intro e
    obtain ⟨j,hj,ht⟩ := bd _ e
    obtain rfl := point_time h rfl ht
    exact h.mem_irrefl _ hj
  · rintro x d hxU ⟨j,a,V,rfl⟩
    obtain ⟨k,hk,ht⟩ := bd _ hxU
    obtain rfl := point_time h rfl ht
    have hw := hu.1 _ hxU
    have ha := b.earlier h ni hX hw hk
    rw [edge_earlier h b.edges hy hw ni hk,hT]
    exact and_congr Iff.rfl (and_iff_right ha)

end ZF.Ray
