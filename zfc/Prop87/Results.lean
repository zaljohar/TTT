import Prop87.Count
import Prop87.Example
import ZF.ReadBound

/-!
# Proposition 8.7 and its link to the very same pre-Transfer carrier

The calculations in ordinary sets and the concrete graph example are
unconditional. Reading an interpreted formula uses the same hypotheses as
ZF.ReadBound. No cardinality is asserted for the stream quotient.
-/
noncomputable section
namespace ZF.TypeCardinal
open Cardinal Ordinal BethCalibration Stage

/-- Proposition 8.7 of the ZFC manuscript, in ordinary sets. -/
theorem proposition_8_7 :
    palette.card = beth ω ∧
    (∀ t : ℕ, (slice t).card = beth (ω + t)) ∧
    carrier.card = beth (ω * 2) :=
  ⟨palette_card, slice_card, carrier_card⟩

/-- The numerical inequalities in (8.2). The final term is a cardinal,
without any assumption or claim about another formalization. -/
theorem comparison :
    carrier.card < beth (ω * 4) ∧ beth (ω * 4 : Ordinal.{0}) < beth (ω_ 1) := by
  rw [carrier_card,beth_lt_beth,beth_lt_beth,lt_omega_iff_card_lt,
    card_mul,card_omega0,card_ofNat,aleph0_mul_ofNat]
  have h : (2 : Ordinal.{0}) < 4 := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_lt (α := Ordinal.{0})).mpr (show 2 < 4 by decide)
  exact ⟨mul_lt_mul_of_pos_left h omega0_pos,aleph0_lt_aleph_one⟩

variable {M : Type} {s : Str M} {e : M → ZFSet.{0}}
variable {A B C F S W E L H b f : M}

/-- Exact sizes for the coded objects of Ray.Built. Each time has a
represented slice, and all its possible representatives have the asserted size. -/
theorem graph_cardinalities (r : Realizes s e) (g : Ray.Built s A B C F S W E) :
    (e C).card = beth ω ∧
    (∀ t : ℕ, ∃ i X, e i = num t ∧ Graph s S i X ∧ (e X).card = beth (ω + t)) ∧
    (∀ t : ℕ, ∀ i X, e i = num t → Graph s S i X → (e X).card = beth (ω + t)) ∧
    (e W).card = beth (ω * 2) := by
  obtain ⟨ec,es,ew⟩ := reads_built r g
  refine ⟨ec ▸ palette_card,?_,?_,ew ▸ carrier_card⟩
  · intro t
    obtain ⟨i,ei⟩ := r.nat_image t
    have sub : slice t ⊆ e W := by rw [ew]; exact ZFSet.subset_iUnion slice t
    obtain ⟨X,ex⟩ := r.full sub
    exact ⟨i,X,ei,(es t i X ei).mpr ex,by rw [ex,slice_card]⟩
  · intro t i X ei h
    rw [(es t i X ei).mp h,slice_card]

/-- Nonvacuity in the explicit bounded universe of BethRealization. -/
theorem concrete_graph :
    ∃ A B C F S W E, Ray.Built Concrete.structureOn A B C F S W E ∧
      (Concrete.val C).card = beth ω ∧
      (∀ t : ℕ, ∃ i X, Concrete.val i = num t ∧ Graph Concrete.structureOn S i X ∧
        (Concrete.val X).card = beth (ω + t)) ∧
      (Concrete.val W).card = beth (ω * 2) := by
  obtain ⟨A,B,C,F,S,W,E,g⟩ := concrete_built
  obtain ⟨hc,hs,_,hw⟩ := graph_cardinalities Concrete.realization g
  exact ⟨A,B,C,F,S,W,E,g,hc,hs,hw⟩

/-- The very same W on which all increasing selections are realized. -/
theorem assembly_card (r : Realizes s e) (sm : Beth.SmallAssembly s L A H b f W E) :
    Code.EveryChain s H b W E ∧ (e W).card = beth (ω * 2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,chains,R,P,F,J,T,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,g,_⟩ := sm
  exact ⟨chains,(graph_cardinalities r g).2.2.2⟩

/-- Read the original purified construction sentence, keeping the same
witness of SmallAssembly and the same pre-Transfer carrier. -/
theorem read_construction (r : Realizes s e) {v : Nat → M}
    (ev : Beth.Construction.eval s v) :
    ∃ A B C D L H b f W E Q, Beth.Four s A B C D L ∧
      Beth.SmallAssembly s L A H b f W E ∧ Code.EveryChain s H b W E ∧
      (e W).card = beth (ω * 2) ∧ (e L).card = beth (ω * 4) ∧
      (∀ x, s.mem x L → e x ∈ Hbelow (beth (ω * 4))) ∧
      Beth.BoundedModel s L H b Q ∧ Beth.SmallDatabase s L H := by
  obtain ⟨A,B,C,D,L,H,b,f,W,E,Q,four,_,card,size,sm,model,db⟩ := r.read_construction ev
  obtain ⟨chains,hw⟩ := assembly_card r sm
  exact ⟨A,B,C,D,L,H,b,f,W,E,Q,four,sm,chains,hw,card,size,model,db⟩

end ZF.TypeCardinal
