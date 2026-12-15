import LJ.Certificates

/-!
Five exact integer sums for the directional first moment. The coefficient square
is not invariant under reflection in the horizontal axis, so both signs are checked.
-/
open PlanarLJ.Analysis
namespace PlanarLJ.RealCheck

def weightCap (n : Nat) : Nat :=
  if n = 0 then 0 else if n = 1 then 996290000000 else
      1061 * (2000*n^3 - 1061) * 10^6 / n^6 + 1

def slopeEntry (s i j : Int) : Nat :=
  (5*(2*i+j) + s*j).natAbs * weightCap (form i j)

def slopeTotal (s : Int) : Nat :=
  ((axisZ 32).map fun i => ((axisZ 32).map (slopeEntry s i)).sum).sum

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 30000 in
theorem slope_totals :
    slopeTotal (-5) = 51607684088520 ∧
    slopeTotal (-1) = 49975667858328 ∧
    slopeTotal 0 = 49655206967980 ∧
    slopeTotal 1 = 49975711924264 ∧
    slopeTotal 5 = 51607904418200 := by decide +kernel

end PlanarLJ.RealCheck
