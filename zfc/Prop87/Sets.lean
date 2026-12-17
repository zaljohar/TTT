import ZF.BethRealization

/-! The literal Kuratowski codes of Section 4, evaluated in ordinary sets.
The bridge to the first-order predicates is in Prop87.ReadGraph. -/
noncomputable section
namespace ZF.TypeCardinal
open BethCalibration BethCardinal Ordinal ZFSet

abbrev N : ZFSet.{0} := (ω : Ordinal.{0}).toZFSet

def basic : ZFSet.{0} := ZFSet.prod {∅} (ZFSet.prod N N)

/-- Ray n+2 is the first possible source of extra colours when n = 0. -/
def extra (n : ℕ) : ZFSet.{0} :=
  ZFSet.prod {ZFSet.pair ∅ ∅} (ZFSet.prod {num (n + 2)} (stage N (n + 2)))

def palette : ZFSet.{0} := basic ∪ (⋃ n : ℕ, extra n)

def points (t : ℕ) (D : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.prod {num t} (ZFSet.prod palette (ZFSet.prod D D.powerset))

def address : ℕ → ZFSet.{0}
  | 0 => N
  | t + 1 => address t ∪ points t (address t)

def slice (t : ℕ) := points t (address t)

def carrier : ZFSet.{0} := ⋃ t : ℕ, slice t

end ZF.TypeCardinal
