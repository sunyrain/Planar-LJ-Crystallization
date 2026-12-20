import NumTrial
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

set_option maxRecDepth 30000
set_option maxHeartbeats 60000000

private theorem trial₀ : Hints.checkTrial false = true := by decide +kernel
private theorem trial₁ : Hints.checkTrial true = true := by decide +kernel

theorem trial_checked (b : Bool) : Hints.checkTrial b = true := by
  cases b
  · exact trial₀
  exact trial₁

variable {B : Bulk ℝ}

theorem trial_size (hb : B.correct) :
    ‖trialVector‖ + (16.16+3.89)*(2/10^8) + freeC ≤ 1.294 := by
  have h : ‖trialVector‖ ≤ 1.13996 :=
    twin_le fun b => (Hints.side_trial hb b (trial_checked b)).1
  unfold freeC
  linarith only [h]

theorem trial_error (hb : B.correct) :
    ‖couple (matrix B).T trialVector - (matrix B).rhs‖ ≤ 2/10^8 :=
  twin_le fun b => (Hints.side_trial hb b (trial_checked b)).2

theorem truncated_size (hb : B.correct) :
    ‖splitSolve (matrix B).T (matrix B).rhs‖ + freeC ≤ 1.294 := by
  have h := (inverseCertificate hb).defect trialVector (matrix B).rhs
  have he := trial_error hb
  have hs := trial_size hb
  rw [norm_sub_rev] at h
  linarith only [h,hs,he,norm_le_norm_sub_add (splitSolve (matrix B).T (matrix B).rhs) trialVector]

end Interpolation

end PlanarLJ.Spectral
