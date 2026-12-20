import SpecGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

theorem sinc_error (x : ℝ) : |Real.sinc x - 1| ≤ |x|^2/6 := by
  have he : Real.sinc |x| = Real.sinc x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,Real.sinc_neg]
  rw [← he,abs_of_nonpos (sub_nonpos.mpr (Real.sinc_le_one _))]
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.sinc_of_ne_zero (abs_pos.mpr hx).ne']
  have hl : 1-|x|^2/6 ≤ Real.sin |x| / |x| := by
    rw [le_div_iff₀ (abs_pos.mpr hx)]
    linarith only [cubic_sine (abs_nonneg x)]
  linarith only [hl]

theorem sinc_deriv : HasDerivAt Real.sinc 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have ht : Tendsto (fun x : ℝ => |x|/6) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => |x|/6) := by fun_prop
    simpa only [ContinuousWithinAt,abs_zero,zero_div] using hc.continuousWithinAt
      (s := ({0}:Set ℝ)ᶜ) (x := 0)
  apply squeeze_zero_norm' _ ht
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < |x| := abs_pos.mpr hx
  rw [slope_def_field,Real.sinc_zero,sub_zero,Real.norm_eq_abs,abs_div,div_le_iff₀ hp]
  exact (sinc_error x).trans_eq (by ring)

theorem sinc_sq (n : ℝ) : HasDerivAt
    (fun s : ℝ => Real.sinc (Real.pi/36*(s-n))^2) 0 n := by
  have he : HasDerivAt Real.sinc 0 (Real.pi/36*(n-n)) := by simpa using sinc_deriv
  have hg := ((hasDerivAt_id' n).sub_const n).const_mul (Real.pi/36)
  convert (he.comp n hg).pow 2 using 1
  simp

end Interpolation

end PlanarLJ.Spectral
