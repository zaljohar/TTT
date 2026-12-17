import ZF.OrbitRanks
import ZF.RadiusBase
import ZF.CountPair

/-! Quantities sufficient for matching a pair of successor ranks.
Here V is their common successor ball, K embeds into the predecessor
orbit set, P is its cardinal power bound for the successor orbit set. -/
namespace ZF.Stab
open Stage Tower Ray Orbit
variable {M : Type} (s : Str M)

def Side (G W A S V K P Y C O : M) :=
  ∃ X f H n m U B D, Tail s W X ∧ Sequence s G S X A f ∧ Balls s W X H ∧
    Num s n ∧ n ≠ s.zero ∧ Succ s n m ∧ Graph s H m V ∧
    value s f n U B ∧ value s f m Y C ∧ Classes s G U B D ∧ Classes s G Y C O ∧
    Embeds s K D ∧ Embeds s O P

end ZF.Stab
