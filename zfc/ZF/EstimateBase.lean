import ZF.RestorePath
import ZF.CardPair
import ZF.RadiusView

namespace ZF.Estimate
open Stage Tower Orbit Ray
variable {M : Type} (s : Str M)

/-- The upper bound at a retained label with no gap immediately following it. -/
def Upper (_N L W G _A _S K : M) :=
  ∀ I a k T Y B O, Num s a → s.mem a I → Succ s k a → Graph s L a T →
  (∀ i, Succ s a i → s.mem i I) → Restore.View s W K I a Y B →
  Classes s G Y B O → Embeds s O T

end ZF.Estimate
