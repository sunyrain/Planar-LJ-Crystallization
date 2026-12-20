import SignLap
import SignLapTaylor
import SignTrack
import SignProofError
import SignWaveTrial
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {B : Bulk ℝ} {p : ProfileJet}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
/-- Only the smooth trigonometric part needs a Taylor enclosure at the
initial frequencies. Its slope uses a linear polynomial and a quadratic
remainder bounded on the entire half-line. -/
theorem start_trig (hb : B.correct) {s : ℝ} (hs : 0 < s) (hu : s ≤ 0.02) :
    -1 ≤ trigModel B true false 1 s := by
  have hc : (BallR.frac 1 100).Holds 0.01 := by
    norm_num [BallR.Holds,BallR.frac,BallR.scale]
  have hx : (⟨0,10^48⟩ : BallR).Holds (s-0.01) := by
    rw [BallR.Holds,abs_le]
    norm_num [BallR.scale]
    constructor <;> linarith
  have ht := taylorB_ok (p := fun i => trigModel B true false (i+1))
    (coeff := fun i => trigJetB true false (i+1) (BallR.frac 1 100))
    (rem := trigBoundB true false 3 (BallR.constant 0)) (d := 2)
    (by norm_num : (0:ℝ) < 0.01) hs (by decide +kernel)
    (fun i t _ => Wave.trigModel_diff B true false (i+1) t)
    (fun i _ => trigJet_ok hb true false (i+1) (by norm_num) hc)
    (fun _ h => trigBound_ok hb true false 3 (by norm_num : |(0:ℝ)| ≤ 30)
      ((le_min (by norm_num) hs.le).trans h.1) BallR.zero) hx
  exact BallR.one.neg.le ht (by decide +kernel)

/-- The weighted dual profile increases throughout the initial interval.
No regularity of the full profile at zero is used. -/
theorem start_check (hb : B.correct) (hp : Tracks B p) (s : ℝ) (hs : 0 < s)
    (hu : s ≤ 0.02) : 0 ≤ p true false 1 s := by
  have he : waveError s 1 ≤ 0.002 := (wave_anti 1 hs.le).trans (by
    norm_num [waveError,fastPrice,slowPrice])
  have hw := (abs_le.mp (hp true false 1 s (by decide +kernel) hs)).1
  linarith only [hw,he,lap_origin hb hs hu,start_trig hb hs hu]

end Interpolation

end PlanarLJ.Spectral
