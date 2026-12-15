import LJ.DirectTrial
/-! A finite certificate for (20). Each squared lattice radius n uses a
rational upper bound from (sqrt(n)-t/1000)^2 ≥ 0. Any positive integer t
works. The iteration here only chooses convenient integers. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


def chooseT (n : Nat) : Nat → Nat
  | 0 => 16000
  | k+1 => let a := chooseT n k
           (a + 10^6*n / a)/2 + 1

def majorMoment (n : Nat) : Nat :=
  if n = 0 then 0 else if n = 1 then 10^8 else
  let t := chooseT n 5
  106100*(10^6*n+t^2)/(t*n^3)+1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 18000 in
theorem finiteMomentSum : tot 22 majorMoment = 761627234 := by decide +kernel

def frozenWeight (B : Bulk R) (p : P R) := modR (lj (alpha B) (norm2 p))
def radialMoment (B : Bulk R) (root : R → R) (p : P R) :=
  root (norm2 p)*frozenWeight B p

theorem frozenWeightBounds {B : Bulk R} (hb : B.correct) {p : P R} (hp : 1 ≤ norm2 p) :
    frozenWeight B p ≤ 1 ∧ 1000*(norm2 p)^3*frozenWeight B p ≤ 2122 := by
  obtain ⟨h0,h1⟩ := strictRatio hb
  have h2 := cubeMono (by grind : (0:R) ≤ 1) hp
  have h3 := cubePos (by grind : 0 < norm2 p)
  have h4 := divCancel (alpha B) _ h3
  have h5 : 0 < alpha B / (norm2 p)^3 := positiveRatio (by grind) h3
  have h6 : alpha B / (norm2 p)^3 ≤ 2 := by apply posCancel h3; grind
  have h7 := OrderedRing.mul_nonneg (Preorder.le_of_lt h5)
    (by grind : 0 ≤ 2-alpha B / (norm2 p)^3)
  have h8 := squareAlways (alpha B / (norm2 p)^3)
  have h9 := OrderedRing.mul_nonneg (Preorder.le_of_lt h3) h8
  have h10 := wellDepth (alpha B) (norm2 p)
  have hw : frozenWeight B p = -lj (alpha B) (norm2 p) := by
    unfold frozenWeight modR lj
    split <;> grind
  rw [hw]
  unfold lj at *
  grind

theorem amgmMoment {t n r w : R} (ht : 0 < t) (hr : 0 ≤ r) (hn : r*r = n)
    (hw : 1000*n^3*w ≤ 2122) :
    t*n^3*(10^8*(r*w)) ≤ 106100*(10^6*n+t^2) := by
  have h1 := squareAlways (1000*r-t)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hw
    (OrderedRing.mul_nonneg (Preorder.le_of_lt ht) hr)
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem nr106100 : (natR 106100 : R) = 106100 := by
  rw [show 106100 = 1061*10^2 by decide,natMul,natPower,nrTen,nr1061]
  grind

theorem boundMoment {B : Bulk R} {root : R → R} (hr : RealField R root) (hb : B.correct)
    (p : P R) (n : Nat) (h : norm2 p = natR n) :
    10^8*radialMoment B root p ≤ natR (majorMoment n) := by
  have ⟨h0,h1⟩ := hr.2.2.1 _ (show 0 ≤ norm2 p by rw [h]; exact natNonneg _)
  unfold radialMoment
  by_cases hz : n = 0
  · rw [majorMoment,if_pos hz]
    rw [hz,show (natR 0:R) = 0 from rfl] at h
    have hr0 := rootCompare (by grind : (0:R) ≤ 0) (by grind : root (norm2 p)*root (norm2 p) ≤ 0*0)
    rw [show root (norm2 p) = 0 by grind,show (natR 0:R) = 0 from rfl]
    grind
  have hp : 1 ≤ norm2 p := by
    have := natOrder (R := R) (by omega : 1 ≤ n)
    have h1 : (natR 1:R) = 1 := by change (0:R)+1 = 1; grind
    grind
  obtain ⟨hw,hw'⟩ := frozenWeightBounds hb hp
  by_cases hu : n = 1
  · rw [majorMoment,if_neg hz,if_pos hu,natPower,nrTen]
    have hh : norm2 p = 1 := by rw [h,hu]; change (0:R)+1 = 1; grind
    have h2 := rootCompare (by grind : (0:R) ≤ 1) (by grind : root (norm2 p)*root (norm2 p) ≤ 1*1)
    have h3 := OrderedRing.mul_le_mul_of_nonneg_left hw h0
    grind
  let t := chooseT n 5
  have ht : 0 < t := by unfold t; rw [chooseT]; exact Nat.succ_pos _
  have hh := amgmMoment (natPos (R := R) ht) h0 h1 hw'
  have hd := Nat.mul_pos ht (Nat.pow_pos (n := 3) (by omega : 0 < n))
  have hk := natOrder (R := R)
    (Nat.le_of_lt (Nat.lt_mul_div_succ (106100*(10^6*n+t^2)) hd))
  have hp' := natPos (R := R) hd
  rw [natMul,natPower] at hp'
  rw [natMul,nr106100,natAdd,natMul,natPower,nrTen,natPower,natMul,natMul,natPower] at hk
  rw [majorMoment,if_neg hz,if_neg hu]
  apply posCancel hp'
  rw [h] at hh ⊢
  exact le_trans hh hk

theorem smallerMomentBox {B : Bulk R} {root : R → R} (hr : RealField R root) (hb : B.correct) :
    10^8*boxSum B.b (radialMoment B root) 22 ≤ 761630000 := by
  have hh : 10^8*boxSum B.b (radialMoment B root) 22 =
      vsum (axisZ 22) (fun i => vsum (axisZ 22) (fun j =>
        10^8*radialMoment B root (latticePoint B.b (intR i) (intR j)))) := by
    rw [boxSum,← vsumPerm (enumerateBox B.b 22),sumFlat,← axisMap]
    simp only [sumMap,sum_mul]
  have hu : 10^8*boxSum B.b (radialMoment B root) 22 ≤ natR (tot 22 majorMoment) := by
    rw [hh,totEq]
    apply sumCompare
    intro i _
    apply sumCompare
    intro j _
    exact boundMoment hr hb _ _ (formMetric hb.2.1 i j)
  have h1 : (natR 1:R) = 1 := by change (0:R)+1 = 1; grind
  have h6 : (natR 6:R) = 6 := by change (0:R)+1+1+1+1+1+1 = 6; grind
  have h7 : (natR 7:R) = 7 := by change (0:R)+1+1+1+1+1+1+1 = 7; grind
  apply le_trans hu
  apply le_trans (natOrder (by rw [finiteMomentSum]; decide : tot 22 majorMoment ≤ 761630000))
  rw [show 761630000 = ((((7*10+6)*10+1)*10+6)*10+3)*10^4 by decide]
  simp only [natMul,natPower,natAdd,nrTen,h1,h6,h7,nr3]
  grind

end
end PlanarLJ.Analysis
