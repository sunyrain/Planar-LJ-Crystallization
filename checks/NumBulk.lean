import NumSum
import NumTelescope
import NumHints
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- The analytic tail and the integer square sums are independent of
the Laplace computations at the interpolation nodes. -/
def z6B : BallR := ⟨6375881558*10^41,7*10^41⟩
def z12B : BallR := ⟨600981392796615*10^36,6*10^36⟩

variable {B : Bulk ℝ}

theorem z6_ok (hb : B.correct) : z6B.Holds B.z6 := by
  have h := LatticeBox.z6_partial hb
  have ht := box_tail hb (by decide : 22 ≤ 192) (c := 1) (Or.inl ⟨rfl,rfl⟩) hb.2.2.2.2.1
  norm_num [z6B,BallR.Holds,BallR.scale,abs_le] at ht h ⊢
  constructor <;> linarith only [h,ht]

theorem z12_ok (hb : B.correct) : z12B.Holds B.z12 := by
  have h := LatticeBox.z12_partial hb
  have ht := box_tail hb (by decide : 22 ≤ 64) (c := 10000000)
    (Or.inr ⟨rfl,rfl⟩) hb.2.2.2.2.2
  norm_num [z12B,BallR.Holds,BallR.scale,abs_le] at ht h ⊢
  constructor <;> linarith only [h,ht]

def qScale (B : Bulk ℝ) := Real.pi/B.b
def qScaleB := πB.div βB
def coreA := (squareB ((squareB qScaleB).mul qScaleB)).div (z12B.smul 1440)
def coreC := ((squareB qScaleB).mul qScaleB).div (z6B.smul 12)
def unitB := ((squareB z6B).div z12B).smul 12
def shiftB := (BallR.frac 445 1000).div unitB

theorem qScale_pos (hb : B.correct) : 0 < qScale B := div_pos Real.pi_pos hb.1

theorem qScale_ok (hb : B.correct) : qScaleB.Holds (qScale B) :=
  pi_ok.div (beta_ok hb) (by decide +kernel)

theorem coreC_ok (hb : B.correct) : coreC.Holds (c₀ B) := by
  have h := ((square_ok (qScale_ok hb)).mul (qScale_ok hb)).div ((z6_ok hb).smul 12)
    (by decide +kernel)
  rw [show c₀ B = (qScale B)^2*qScale B/(↑(12:ℕ)*B.z6) by
    unfold c₀ qScale; push_cast; ring]
  exact h

theorem coreA_ok (hb : B.correct) : coreA.Holds (a₀ B) := by
  have h := (square_ok ((square_ok (qScale_ok hb)).mul (qScale_ok hb))).div
    ((z12_ok hb).smul 1440) (by decide +kernel)
  rw [show a₀ B = ((qScale B)^2*qScale B)^2/(↑(1440:ℕ)*B.z12) by
    unfold a₀ qScale; push_cast; ring]
  exact h

theorem unit_ok (hb : B.correct) : unitB.Holds (unitCost B) := by
  have h := ((square_ok (z6_ok hb)).div (z12_ok hb) (by decide +kernel)).smul 12
  rw [show unitCost B = ↑(12:ℕ)*(B.z6^2/B.z12) by unfold unitCost eStar; push_cast; ring]
  exact h

theorem cost_ok : (BallR.frac 445 1000).Holds Dcost := by
  norm_num [BallR.Holds,BallR.frac,BallR.scale,Dcost]

theorem shift_ok (hb : B.correct) : shiftB.Holds (Dcost/unitCost B) :=
  cost_ok.div (unit_ok hb) (by decide +kernel)

theorem scale_bounds (hb : B.correct) :
    3.6 ≤ qScale B ∧ qScale B ≤ 3.63 ∧ 0 < a₀ B ∧ a₀ B ≤ c₀ B ∧ c₀ B ≤ 1 := by
  have h36 : (BallR.frac 36 10).Holds 3.6 := by
    norm_num [BallR.Holds,BallR.frac,BallR.scale]
  have h363 : (BallR.frac 363 100).Holds 3.63 := by
    norm_num [BallR.Holds,BallR.frac,BallR.scale]
  exact ⟨h36.le (qScale_ok hb) (by decide +kernel),(qScale_ok hb).le h363 (by decide +kernel),
    (coreA_ok hb).pos (by decide +kernel),(coreA_ok hb).le (coreC_ok hb) (by decide +kernel),
    (coreC_ok hb).le BallR.one (by decide +kernel)⟩

end Interpolation

end PlanarLJ.Spectral
