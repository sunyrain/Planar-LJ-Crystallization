import NumPoints
import NumRepeat
import NumDecay
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- All inhomogeneous terms are kept here, including the repetition
of the fixed trigonometric column at residue zero. -/
theorem source_bound {B : Bulk ℝ} (hb : B.correct) (b : Bool) :
    Budget ((matrix B).s b) sourceCap := by
  have ht := Laplace.raw_budget hb b
  have hf := (exchange_fixed hb).scale freeC
  have hs := (exchange_slow hb).scale (slow (!b))
  have hr := (repeat_budget (le_refl (0:ℤ)) (by decide) false).scale freeC
  have h := ((ht.sub hf).sub hs).sub hr
  have hp : |slow (!b)| = slowP := by cases b <;> norm_num [slow,slowP]
  rw [abs_of_pos (by norm_num [freeC] : 0 < freeC),hp] at h
  convert h using 1
  · funext i
    by_cases hi : Active i.1 <;> simp [matrix,restrictRow,source,hi]
  unfold sourceCap
  ring

end Interpolation

end PlanarLJ.Spectral
