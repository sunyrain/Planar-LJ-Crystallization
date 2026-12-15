import Std

/-!
Integer certificates. This file uses only the standard library. All inequalities
are over natural numbers, with the displayed denominators cleared. No external
solver and no evaluation of proof goals by compiled native code.
-/
namespace PlanarLJ.Exact

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- 0.855 squared twice is larger than 1.2091 squared.
    Also checks the two short-bond bounds in the proof of Lemma 2. -/
theorem shortBonds :
    2 * 8550^2 > 12091^2 ∧
    1310^2 < 2 * 930^2 ∧
    1310^2 < 855^2 + 1000^2 ∧
    100 * 1310^2 < 118 * 2 * 855^2 := by decide

/-- The diameter-disc and four-point circumcircle tests used at good faces. -/
theorem goodFaceBounds :
    102^2 < 2 * 82^2 ∧ 2 * 102 < 3 * 82 ∧
    2 * 1020^2 < 3 * 855^2 ∧ 1000^2 < 3 * 855^2 := by decide

/-- The norm i²+ij+j², for i = p-6 and j = q-6. -/
def normShifted (p q : Nat) : Nat :=
  p*p + p*q + q*q + 108 - (18*p + 18*q)

def norms : List Nat :=
  ((List.range 13).flatMap fun p => (List.range 13).map (normShifted p)).filter
    (fun n => decide (0 < n ∧ n < 25))

theorem distinctShells :
    norms.length = 84 ∧
    [1,3,4,7,9,12,13,16,19,21].map (fun n => norms.count n) =
    [6,6,6,12,6,6,12,6,12,12] := by decide

/-- In every shell r represents an upper bound on 10^4 sqrt(n).
    The cost c is in units of 10^(-6); denominator b is bounded below
    by 866/1000. For n>1 the attraction bound is x (2-x),
    x = 1061/(1000 n^3). -/
def checkRow (n mult r c : Nat) : Bool :=
  let d := 1000 * n^3
  let a := if n = 1 then d^2 else 1061 * (2*d - 1061)
  decide (n * 10000^2 ≤ r^2 ∧
    mult * r * a * 1000 * 1000000 ≤ c * 10000 * d^2 * 6 * 866)

theorem shellRounding :
    (checkRow 1 6 10000 1154735 &&
     checkRow 3 6 17321 154106 &&
     checkRow 4 6 20000 75939 &&
     checkRow 7 12 26458 37745 &&
     checkRow 9 6 30000 10077 &&
     checkRow 12 6 34642 4911 &&
     checkRow 13 12 36056 8041 &&
     checkRow 16 6 40000 2393 &&
     checkRow 19 12 43589 3115 &&
     checkRow 21 12 45826 2425) = true ∧
    1154735 + 154106 + 75939 + 37745 + 10077 + 4911 + 8041 +
        2393 + 3115 + 2425 = 1453487 := by decide

/-- Exterior integral bound 2.122 × 8 / (18 × 0.866 × (9/2)^3)
    and the last two rational comparisons in (20), (34). -/
theorem radiusComparison :
    4 * 866^2 < 3 * 1000^2 ∧
    2122 * 8 * 2^3 * 2840913 = 33952 * 18 * 866 * 9^3 ∧
    15 * (1453487 * 2840913 + 33952 * 1000000) < 22 * 1000000 * 2840913 ∧
    150 = 6 * 22 + 6 * 3 := by decide

/-- Lower and upper rational comparisons used in §6.1. The transcendental
    bounds on π and the geometry leading to these inputs are separate. -/
theorem sixfoldNumerics :
    1733^2 > 3 * 1000^2 ∧ 2236^2 < 5 * 1000^2 ∧
    (3140^2 + 3 * (3466 - 3140)^2) * 100^2 < 4 * 3140^2 * 51^2 ∧
    134^2 * 252^2 + 22^2 * 1000^2 < 160^2 * 252^2 ∧
    51 * 22 * 20000 < 3236 * 100 * 7 * 10 ∧
    16 * 20000 < 3236 * 100 := by decide

/-- Numerical implication at the end of Appendix B, conditional on the two
    input scores 21013107 and 260975. LT = (2(1+.36/1.83))·2/w⁴·(1−.5/w²). -/
theorem lastPackingComparison :
    let n := 2677927145145986528997
    let d := 844072380199772500000
    let tN := 2 * (183 + 36) * 100^4 * (2 * 133^2 - 100^2)
    let tD := 183 * 133^6
    (tN * 10000000 + (21013107 - 260975) * tD) * d = n * tD * 10000000 ∧
    100*n < 318*d := by decide

/-- Appendix B.1: D(A0)+3.382/A0>3.19 and monotonicity test at A0.
    Also D(1.06091/.82^6)>3.28. -/
theorem closestPairThresholds :
    let a := 106091 * 1000^6
    let b := 100000 * 855^6
    let c := 100000 * 820^6
    1720*a^2 > 3382*b^2 ∧
    1720*a^2 + 3382*b^2 > (3190+2720)*a*b ∧
    172*a > (328+272)*c := by decide

/-- Appendix A.4. Cleared exact denominators for the contraction and the
    proposed tails. The operator bounds are inputs, not outputs of this lemma. -/
theorem contractionArithmetic :
    let D := 10^16
    let r := 250000000 + (70 + 2450000) * 2005 * 376 / 100
    let k := 250000000 * 100 + (70 + 2450000) * 2005 * 376
    let den := 10^29
    let c := 150 * (70 + 2450000) * (10^11) + 14365 * 127 * (10^13) + 11
    k = r * 100 ∧
    r * 10^7 < 19 * D ∧
    c * D * 10^11 < (D-r) * 59 * den ∧
    2005 * 376 * 59 * 10^7 < 45 * 100 * 10^11 := by decide

/-- Appendix E.2. The two simple numerical comparisons in the layer trial.
    The b denominator can be dropped in a lower bound since 0<b<1. -/
theorem layerArithmetic :
    156 * 1061^2 + 84 * 1061 * 1000 < 265 * 1000^2 ∧
    32 * 7 + 32 * 6 + 6 * 7 < 11 * 6 * 7 ∧
    6 * 50000 * 2000000 > 1500 * 100 * 2000000 + 100 * 50000^2 := by decide

end PlanarLJ.Exact
