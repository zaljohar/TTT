import ZF.TypedUnique

/-!
# The supported-chain criterion for typed comprehension

The set I of windows covers the numerical ranks and is directed under
inclusion. For example, its members can be all finite initial segments.
Different windows can use different action sets G, stabilizer bases S
and action tables A. Neither a global group action nor a simultaneous
choice of coordinates for all windows is assumed.

Only the following consequences of group actions are needed. Each index
acts by a permutation. Every point is fixed on a basic stabilizer, and
two basic stabilizers have a common refinement. Membership at each link
is preserved, columns are extensional, and every internally available
subset invariant on one basic stabilizer is represented by a column.
-/
namespace ZF.Code.Support
variable {M : Type} (s : Str M)

def Edge (E k x y : M) :=
  s.mem (c s (c s k (su s k)) (c s x y)) E

def Act (A g k x y : M) :=
  s.mem (c s g (c s k (c s x y))) A

def ActBij (u A g k : M) : Prop :=
  (∀ x, s.mem x u → ∃ y, s.mem y u ∧ Act s A g k x y) ∧
  (∀ y, s.mem y u → ∃ x, s.mem x u ∧ Act s A g k x y) ∧
  (∀ x y z, s.mem x u → s.mem y u → s.mem z u → Act s A g k x y → Act s A g k x z → y = z) ∧
  (∀ x y z, s.mem x u → s.mem y u → s.mem z u → Act s A g k x z → Act s A g k y z → x = y)

def Refines (I : M) : Prop :=
  ∀ X Y, s.mem X I → s.mem Y I →
    ∃ Z, s.mem Z I ∧ TreeRec.Sub s X Z ∧ TreeRec.Sub s Y Z

def Cover (b I : M) : Prop :=
  (∀ k, (store s b).num k → ∃ J, s.mem J I ∧ s.mem k J) ∧ Refines s I

def Basis (G S : M) : Prop :=
  (∃ F, s.mem F S) ∧
  (∀ F, s.mem F S → TreeRec.Sub s F G) ∧
  (∀ F D, s.mem F S → s.mem D S →
    ∃ B, s.mem B S ∧ TreeRec.Sub s B F ∧ TreeRec.Sub s B D)

def At (u E G S A k : M) : Prop :=
  (∀ g, s.mem g G → ActBij s u A g k) ∧
  (∀ x, s.mem x u → ∃ F, s.mem F S ∧ ∀ g, s.mem g F → Act s A g k x x) ∧
  (∀ g x y z w, s.mem g G → s.mem x u → s.mem y u → s.mem z u → s.mem w u →
    Act s A g k x z → Act s A g (su s k) y w → (Edge s E k x y ↔ Edge s E k z w)) ∧
  (∀ y z, s.mem y u → s.mem z u → (∀ x, s.mem x u → (Edge s E k x y ↔ Edge s E k x z)) → y = z) ∧
  (∀ X F, TreeRec.Sub s X u → s.mem F S →
    (∀ g x y, s.mem g F → s.mem x u → s.mem y u → Act s A g k x y → (s.mem x X ↔ s.mem y X)) →
    ∃ z, s.mem z u ∧ ∀ x, s.mem x u → (Edge s E k x z ↔ s.mem x X))

def Frame (b u E J G S A : M) :=
  Basis s G S ∧ ∀ k, (store s b).num k → s.mem k J → At s u E G S A k

def Windows (b u E : M) :=
  ∃ I, Cover s b I ∧ ∀ J, s.mem J I → ∃ G S A, Frame s b u E J G S A

def Get (v i x : M) := s.mem (c s i x) v

def Sat (T m v q : M) := s.mem (c s m (c s v q)) T

/-- At each coordinate the two values either transform into one another
or coincide with the value in the base assignment. The second alternative
allows parameters to be frozen without having to collect a set of all free names. -/
def Near (b A g m v w w' : M) :=
  ∀ i k x y, (store s b).ap m i k → Get s w i x → Get s w' i y →
    Act s A g k x y ∨ (x = y ∧ Get s v i x)

/-- The support may depend on the formula, window, action and base valuation.
It is chosen before the changed valuations or existential witnesses are given. -/
def Stable (b a T S A m q : M) :=
  ∀ v, s.mem v a → ∃ F, s.mem F S ∧ ∀ g w w', s.mem g F → s.mem w a → s.mem w' a →
    Near s b A g m v w w' → (Sat s T m w q ↔ Sat s T m w' q)

def Local (b u a E T I m q : M) :=
  ∃ K, s.mem K I ∧ ∀ J G S A, s.mem J I → TreeRec.Sub s K J → Frame s b u E J G S A →
    Stable s b a T S A m q

variable {s} {b u a E T I m q p A g v w w' H k i x y : M}

theorem near_push (sy : Syntax s (store s b) H) (full : FullAssignments s b u a)
    (hm : (store s b).env m) (hk : (store s b).num k)
    (near : Near s b A g m v w w') (act : Act s A g k x y)
    {r v' d d' : M}
    (base : Push s (store s b) (tables s u s.zero a s.zero s.zero) v r v')
    (pw : Push s (store s b) (tables s u s.zero a s.zero s.zero) w x d)
    (pw' : Push s (store s b) (tables s u s.zero a s.zero s.zero) w' y d') :
    Near s b A g (put s k m) v' d d' := by
  obtain ⟨_,syn,_,maps,_,_,_,_,casesN,_,_,_,_,typed,uniq,total,_⟩ := sy
  obtain ⟨_,put0,putS,_⟩ := maps
  intro j l z z' hj hz hz'
  rcases casesN j (typed _ _ _ hj).2.1 with rfl|⟨a,ha,rfl⟩
  · obtain rfl := uniq _ _ _ _ hj (put0 k m hk hm)
    obtain rfl := ((full _).mp pw.1).2.2 _ _ _ syn.1 hz pw.2.1
    obtain rfl := ((full _).mp pw'.1).2.2 _ _ _ syn.1 hz' pw'.2.1
    exact .inl act
  · obtain ⟨t,ht⟩ := total m a hm ha
    obtain rfl := uniq _ _ _ _ hj (putS _ _ _ _ hk ht)
    rcases near _ _ _ _ ht ((pw.2.2 a z ha).mp hz) ((pw'.2.2 a z' ha).mp hz') with h|⟨e,h⟩
    · exact .inl h
    · exact .inr ⟨e,(base.2.2 a z ha).mpr h⟩

theorem near_update (sy : Syntax s (store s b) H) (full : FullAssignments s b u a)
    (hv : s.mem v a) (hi : (store s b).ap m i k) (act : Act s A g k x y)
    (pw : Upd (store s b) (tables s u s.zero a s.zero s.zero) v i x w)
    (pw' : Upd (store s b) (tables s u s.zero a s.zero s.zero) v i y w') :
    Near s b A g m v w w' := by
  intro j l z z' hj hz hz'
  have nj := (Shift.app sy hj).2.1
  by_cases ji : j = i
  · subst j
    obtain rfl := Shift.ap_unique sy hj hi
    obtain rfl := ((full _).mp pw.1).2.2 _ _ _ nj hz pw.2.1
    obtain rfl := ((full _).mp pw'.1).2.2 _ _ _ nj hz' pw'.2.1
    exact .inl act
  · have hvz := (pw.2.2 _ _ nj ji).mp hz
    have hvz' := (pw'.2.2 _ _ nj ji).mp hz'
    exact .inr ⟨((full _).mp hv).2.2 _ _ _ nj hvz hvz',hvz⟩

end ZF.Code.Support
