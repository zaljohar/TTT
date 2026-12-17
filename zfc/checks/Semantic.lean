import ZF.EndToEnd

/-!
Seven semantic checks for the internal ZFC reconstruction. Each check is
a theorem in Lean. They use the definitions of the submitted calculus and
do not assume the existence of a model of ZFC or a consistency axiom.
-/

namespace ZF.SemanticAudit
open Code Stage
set_option maxRecDepth 60000
set_option maxHeartbeats 65000000

/-- S1. Exactly eight fixed axiom formulas plus the two pure schemata.
Both directions matter, including the purity side conditions. -/
theorem axiom_inventory (p : Form) :
    PureZFC p ↔
    (p = SetAx.extensionality ∨ p = SetAx.emptySet ∨ p = SetAx.pairing ∨
     p = SetAx.unionAx ∨ p = SetAx.power ∨ p = SetAx.infinityAx ∨
     p = SetAx.foundation ∨ p = SetAx.choice) ∨
    (∃ q, PureForm q ∧ p = SetAx.sep q) ∨
    (∃ q, PureForm q ∧ p = SetAx.total q) := by
  constructor
  · intro hp
    cases hp with
    | base h =>
      left
      cases h
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr (.inl rfl))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
    | sep q h => exact .inr (.inl ⟨q,h,rfl⟩)
    | total q h => exact .inr (.inr ⟨q,h,rfl⟩)
  · rintro ((rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|⟨q,h,rfl⟩|⟨q,h,rfl⟩)
    · exact .base .ext
    · exact .base .empty
    · exact .base .pair
    · exact .base .union
    · exact .base .power
    · exact .base .inf
    · exact .base .foundation
    · exact .base .choice
    · exact .sep q h
    · exact .total q h

variable {M : Type} {s t : Str M}

/-- S2. Changing the interpretations of the auxiliary constant and pair
operation arbitrarily leaves the theory and the six listed claims invariant. -/
theorem membership_only (hm : s.mem = t.mem) (v : Nat → M) :
    (PureModels s ↔ PureModels t) ∧
    (Route.Assembly.eval s v ↔ Route.Assembly.eval t v) ∧
    (Route.Transfer.eval s v ↔ Route.Transfer.eval t v) ∧
    (Beth.Construction.eval s v ↔ Beth.Construction.eval t v) ∧
    (Beth.BoundedExistence.eval s v ↔ Beth.BoundedExistence.eval t v) ∧
    (Finite.AllBounds.eval s v ↔ Finite.AllBounds.eval t v) ∧
    (NFConsistency.eval s v ↔ NFConsistency.eval t v) :=
  ⟨⟨fun h => h.transfer hm, fun h => h.transfer hm.symm⟩,
   Erase.pure_eval hm Route.assembly_sentence.1,
   Erase.pure_eval hm Route.transfer_sentence.1,
   Erase.pure_eval hm Beth.construction_is_sentence.1,
   Erase.pure_eval hm Beth.bounded_is_sentence.1,
   Erase.pure_eval hm Finite.all_bounds_sentence.1,
   Erase.pure_eval hm consistency_is_sentence.1⟩

/-- S3. The carrier and edge table are fixed before either internal
parameter. The two requested blocks may have different local coordinates. -/
theorem simultaneous_blocks (h : Models s) :
    ∃ H b f u E, TreeRec.Good s H ∧ Canonical s H b ∧ Ranks.Iso s b f ∧
      (∃ x, s.mem x u) ∧
      ∀ r n r' n', Selection s b r → Num s n → Selection s b r' → Num s n' →
        ∃ G S D G' S' D', Code.Block s f n u E r G S D ∧
          Code.Block s f n' u E r' G' S' D' := by
  let _ : Nonempty M := ⟨s.zero⟩
  let v := fun (_ : Nat) => s.zero
  have a := sound ((pure_iff Route.assemblySentence.form).mp Route.pure_assembly) M s h v
  obtain ⟨H,b,f,u,E,g,k,i,w,R⟩ := Route.assemble_chains h
    ((Route.assemblySentence.correct s v).mp a)
  refine ⟨H,b,f,u,E,g,k,i,w,?_⟩
  intro r n r' n' hr hn hr' hn'
  obtain ⟨G,S,D,d⟩ := R r n hr hn
  obtain ⟨G',S',D',d'⟩ := R r' n' hr' hn'
  exact ⟨G,S,D,G',S',D',d,d'⟩

/-- S4. Apply Transfer to the separately proved tangled model. For every
pair of elements there are actual images under one permutation, independent
of the two ranks, preserving and reflecting the typed relation. -/
theorem shift_on_pairs (h : Models s) :
    ∃ H b u E f a L T, TreeRec.Good s H ∧ Canonical s H b ∧ (∃ x, s.mem x u) ∧
      Iter.Permutation s u f ∧ FullAssignments s b u a ∧ ExactLab s b H L ∧
      TypedTruth s b u a E L T ∧ TypedConditions s b u a E L T ∧
      ∀ x y, s.mem x u → s.mem y u →
        ∃ z w, s.mem z u ∧ s.mem w u ∧ Iter.graph s f x z ∧ Iter.graph s f y w ∧
          ∀ i j, (store s b).num i → (store s b).num j →
            (Iter.edge s E i j x y ↔ Iter.edge s E (su s i) (su s j) z w) := by
  let _ : Nonempty M := ⟨s.zero⟩
  let v := fun (_ : Nat) => s.zero
  have tt := sound ((pure_iff tangledSentence.form).mp Route.pure_tangled) M s h v
  have tr := sound ((pure_iff (.imp tangledSentence.form witnessSentence.form)).mp
    Route.pure_transfer) M s h v
  obtain ⟨H,b,u,E,f,a,L,T,g,k,nonempty,perm,shift,asgn,lab,truth,conds⟩ :=
    (witnessSentence.correct s v).mp (tr tt)
  refine ⟨H,b,u,E,f,a,L,T,g,k,nonempty,perm,asgn,lab,truth,conds,?_⟩
  intro x y hx hy
  obtain ⟨z,hz,xz⟩ := perm.1 x hx
  obtain ⟨w,hw,yw⟩ := perm.1 y hy
  exact ⟨z,w,hz,hw,xz,yw,fun i j hi hj =>
    (shift i j x y z w hi hj hx hy hz hw xz yw).symm⟩

/-- S5. Extract the very tuple with syntax, assignments and truth from
the fourth block. Its hereditary bound includes strict non-embeddability.
The least proof database is also in this block and omits the bad judgment. -/
theorem bounded_data (h : Models s) :
    ∃ N B C D L H b u r a t l d, Ray.Omega s N ∧ Beth.Block s N B ∧
      Beth.Block s B C ∧ Beth.Block s C D ∧ Beth.Block s D L ∧
      Syntax s (store s b) H ∧ Assignments s (store s b) (tables s u r a t l) ∧
      Truth s (store s b) (tables s u r a t l) ∧ NFconditions (store s b) (tables s u r a t l) ∧
      s.mem (Beth.modelTuple s H b u r a t l) L ∧
      Beth.Hereditary s D (Beth.modelTuple s H b u r a t l) ∧
      (∃ A, Tr s A ∧ s.mem (Beth.modelTuple s H b u r a t l) A ∧
        Tower.Embeds s A L ∧ ¬ Tower.Embeds s L A) ∧
      s.mem d L ∧ Code.Closed s (store s d) ∧ ¬ (store s d).pr (o s) (o s) ∧
      (∀ z, Code.Closed s (store s z) → ∀ x, s.mem x d → s.mem x z) ∧
      (∀ x, s.mem x d ↔ s.mem x H ∧ Finite.Reach s H x) := by
  let _ : Nonempty M := ⟨s.zero⟩
  let v := fun (_ : Nat) => s.zero
  have c := sound ((pure_iff Beth.constructionSentence.form).mp Beth.pure_construction) M s h v
  obtain ⟨N,B,C,D,L,H,b,_,_,_,u,⟨omega,b₁,b₂,b₃,b₄⟩,size,_,_,
    ⟨r,a,t,l,inside,sy,asgn,truth,nf⟩,d,hd,cl,neg,least,reach⟩ :=
    (Beth.constructionSentence.correct s v).mp c
  exact ⟨N,B,C,D,L,H,b,u,r,a,t,l,d,omega,b₁,b₂,b₃,b₄,sy,asgn,truth,nf,inside,
    (size _ inside).1,(size _ inside).2,hd,cl,neg,least,reach⟩

/-- S6. Every internally natural depth has a unique level. Thus the
no-refutation assertion cannot be satisfied by omitting a level. -/
theorem total_safe_levels (h : Models s) :
    ∀ n, Num s n → ∃! X, Value s n X ∧ ∀ u, s.mem u X → ¬ Finite.Refutes s u := by
  let _ : Nonempty M := ⟨s.zero⟩
  let v := fun (_ : Nat) => s.zero
  have p := sound ((pure_iff conSentence.form).mp zfc_proves_con_nf) M s h v
  have safe := (Finite.uniform_iff h).mp ((conSentence.correct s v).mp p)
  intro n hn
  obtain ⟨X,hX,unique⟩ := uniqueValue h hn
  exact ⟨X,⟨hX,safe n hn X hX⟩,fun Y hY => unique Y hY.1⟩

/-- S7. Test the other route, starting with its all-depths theorem.
An actual external NF derivation of bottom would force a finite
contradiction using only pure ZFC premises. -/
theorem finite_refutation_transfer (bad : Direct.DB.Derives [] .bot) :
    ∃ A : List Form, (∀ q ∈ A, PureZFC q ∧ PureForm q) ∧
      Proves (fun q => q ∈ A) .bot := by
  have p : Proves PureZFC .bot := by
    apply (pure_iff .bot).mpr
    apply complete
    intro X _ r h v
    have all := sound ((pure_iff Finite.uniformSentence.form).mp Route.zfc_all_bounds) X r h v
    have c := (Finite.uniform_iff h).mpr ((Finite.uniformSentence.correct r v).mp all)
    exact c.external (Code.ModelsFree h) bad
  obtain ⟨A,hA,proof⟩ := p.finite_support
  exact ⟨A,fun q hq => ⟨hA q hq,(hA q hq).pure⟩,proof⟩

#print axioms axiom_inventory
#print axioms membership_only
#print axioms simultaneous_blocks
#print axioms shift_on_pairs
#print axioms bounded_data
#print axioms total_safe_levels
#print axioms finite_refutation_transfer
end ZF.SemanticAudit
