import Prop87

/-!
# Seven semantic checks on Proposition 8.7

The first six checks use ordinary ZFC sets and the original graph and
construction predicates. The last compares them with the actual TTT
relations and every supported rank in the direct implementation.
-/
namespace ZF.TypeCardinal.Audit
open Cardinal Ordinal ZFSet BethCalibration Stage

variable {M : Type} {s : Str M} {e : M → ZFSet.{0}}
variable {A B C F S W E : M}

/-- C1. The represented extra-ray criterion starts exactly at two.
Each finite family on a ray remains strictly below the full palette. -/
theorem ray_cutoff (r : Realizes s e) (i : M) (n : ℕ) (hi : e i = num n) :
    (Ray.Large s i ↔ 2 ≤ n) ∧
    (extra n).card = beth ((n + 2 : ℕ) : Ordinal) ∧
    (extra n).card < palette.card := by
  refine ⟨reads_large r hi,extra_card n,?_⟩
  rw [extra_card,palette_card,beth_lt_beth]
  exact natCast_lt_omega0 _

/-- C2. Test the actual tuple code, including unrestricted independent
subset choice. The time tag makes distinct slices disjoint. -/
theorem point_fields (t k : ℕ) (c d U : ZFSet.{0}) :
    ZFSet.pair (num k) (ZFSet.pair c (ZFSet.pair d U)) ∈ slice t ↔
      k = t ∧ c ∈ palette ∧ d ∈ address t ∧ U ⊆ address t := by
  rw [slice,points,pair_mem_prod,mem_singleton,num_inj.eq_iff,
    pair_mem_prod,pair_mem_prod,mem_powerset]

/-- C3. Successive slices strictly grow by the powerset rule, and are
cofinal in the cardinal of the complete carrier without ever attaining it. -/
theorem slice_growth :
    (slice 0).card = palette.card ∧
    (∀ t : ℕ, (slice (t+1)).card = 2 ^ (slice t).card ∧
      (slice t).card < (slice (t+1)).card ∧ (slice (t+1)).card < carrier.card) ∧
    (⨆ t : ℕ, (slice t).card) = carrier.card := by
  obtain ⟨hc,hs,hw⟩ := proposition_8_7
  refine ⟨by rw [hs,hc,Nat.cast_zero,add_zero],?_,?_⟩
  · intro t
    have step : (slice (t+1)).card = 2 ^ (slice t).card := by
      rw [hs,hs,Nat.cast_succ,← add_assoc,beth_add_one]
    refine ⟨step,(Cardinal.cantor _).trans_eq step.symm,?_⟩
    rw [hs,hw,beth_lt_beth,Ordinal.mul_two]
    exact add_lt_add_right (natCast_lt_omega0 _) _
  · simp_rw [hs]
    rw [hw,Ordinal.mul_two,← iSup_add_natCast,isNormal_beth.leftOrdContinuous.map_ciSup
      Ordinal.bddAbove_of_small]

/-- C4. Every represented natural time has a unique actual set in
the old slice graph, and the set is exactly the corresponding slice. -/
theorem unique_slice (r : Realizes s e) (g : Ray.Built s A B C F S W E)
    (i : M) (t : ℕ) (ei : e i = num t) :
    ∃! X, Graph s S i X ∧ e X = slice t ∧ e X ⊆ e W := by
  obtain ⟨_,es,ew⟩ := reads_built r g
  obtain ⟨j,X,ej,hX,_⟩ := (graph_cardinalities r g).2.1 t
  have ex := (es t j X ej).mp hX
  refine ⟨X,⟨(es t i X ei).mpr ex,ex,?_⟩,fun Y hY => r.inj (hY.2.1.trans ex.symm)⟩
  rw [ex,ew]
  exact ZFSet.subset_iUnion slice t

/-- C5. No model premise is needed for an actual instance of the old
graph. Its stored slices have strictly increasing sizes below its carrier. -/
theorem concrete_growth :
    ∃ A B C F S W E, Ray.Built Concrete.structureOn A B C F S W E ∧
      Concrete.val W = carrier ∧
      ∀ t : ℕ, ∃ i X j Y, Concrete.val i = num t ∧ Concrete.val j = num (t+1) ∧
        Graph Concrete.structureOn S i X ∧ Graph Concrete.structureOn S j Y ∧
        (Concrete.val X).card < (Concrete.val Y).card ∧
        (Concrete.val Y).card < (Concrete.val W).card := by
  obtain ⟨A,B,C,F,S,W,E,g,_,all,_⟩ := concrete_graph
  obtain ⟨_,es,ew⟩ := reads_built Concrete.realization g
  refine ⟨A,B,C,F,S,W,E,g,ew,?_⟩
  intro t
  obtain ⟨i,X,ei,hX,_⟩ := all t
  obtain ⟨j,Y,ej,hY,_⟩ := all (t+1)
  refine ⟨i,X,j,Y,ei,ej,hX,hY,?_⟩
  rw [(es t i X ei).mp hX,(es (t+1) j Y ej).mp hY,ew]
  exact (slice_growth.2.1 t).2

/-- C6. Extract one pre-Transfer W for every selection and keep the
four-block hereditary bound on that very W. No size is inferred for Q. -/
theorem same_assembly (r : Realizes s e) (v : Nat → M) (ev : Beth.Construction.eval s v) :
    ∃ A H b f W E L Q, Beth.SmallAssembly s L A H b f W E ∧
      Code.EveryChain s H b W E ∧ Beth.BoundedModel s L H b Q ∧
      (e W).card = beth (ω + ω) ∧ (e W).card < (e L).card ∧
      (BethCardinal.hull (e W)).card < (e L).card ∧ (e L).card < beth (ω_ 1) := by
  obtain ⟨A,_,_,_,L,H,b,f,W,E,Q,_,sm,ch,hw,hl,her,model,_⟩ := read_construction r ev
  have hW : s.mem W L := sm.2.2.2.2.1
  refine ⟨A,H,b,f,W,E,L,Q,sm,ch,model,?_,?_,?_,?_⟩
  · rw [hw,Ordinal.mul_two]
  · rw [hw,hl,← carrier_card]
    exact comparison.1
  · rw [hl]
    exact her W hW
  · rw [hl]
    exact comparison.2

/-- C7. Direct TTT gives a unique column for each comprehension request
on the very same full-sized domain. Each admissible supported rank has
that size and every individual time fibre is smaller. -/
theorem all_types (I : Direct.Profile.Omit) (hI : Direct.Profile.Good I) (n : ℕ) :
    #(Direct.realRays.Rank I n) = carrier.card ∧
    #(Direct.realRays.W) = beth (ω + ω) ∧
    #{x : Direct.Realization.W // x.time = n} < #(Direct.realRays.W) ∧
    ∀ (a t : ℕ → ℕ), StrictMono a → ∀ (v : ℕ → Direct.realRays.W)
      (p : Direct.Form), p.Strat t → ∀ i, ∃! y, ∀ x,
        Direct.realRays.membership (a (t i)) (a (t i + 1)) x y ↔
          p.eval Direct.realRays.membership (a ∘ t) (Function.update v i x) := by
  obtain ⟨tt,hw⟩ := Direct.ttt_exact_cardinality
  obtain ⟨_,hs,_⟩ := agreement
  refine ⟨(Direct.rank_exact_cardinality I hI n).trans carrier_card.symm,
    by rw [hw,Ordinal.mul_two],?_,?_⟩
  · rw [hs n,slice_card,hw,Ordinal.mul_two,beth_lt_beth]
    exact add_lt_add_right (natCast_lt_omega0 _) _
  intro a t ha v p hp i
  obtain ⟨y,hy⟩ := tt.comp a t ha v p hp i
  exact ⟨y,hy,fun z hz => tt.ext _ _ (ha (Nat.lt_succ_self (t i))) z y
    (fun x => (hz x).trans (hy x).symm)⟩

#print axioms ray_cutoff
#print axioms point_fields
#print axioms slice_growth
#print axioms unique_slice
#print axioms concrete_growth
#print axioms same_assembly
#print axioms all_types
end ZF.TypeCardinal.Audit
