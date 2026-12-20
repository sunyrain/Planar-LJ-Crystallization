import GaussSmall
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

/-- A finite-interval moment bound. It also covers the endpoint d = 0. -/
theorem second_moment {d : ℝ} (hd : 0 ≤ d) :
    (∫ u, d^3 * u^2 * Real.exp (-d*u) ∂smallMeasure) ≤ 2 := by
  let g := fun u : ℝ => -(d^2*u^2 + 2*d*u + 2) * Real.exp (-d*u)
  have he : (∫ u in (0:ℝ)..1, d^3*u^2*Real.exp (-d*u)) = g 1 - g 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u _
      have hu := hasDerivAt_id' u
      have hh := (((((hu.pow 2).const_mul (d^2)).add
        (hu.const_mul (2*d))).add_const 2).neg).mul ((hu.const_mul (-d)).exp)
      convert hh using 1
      simp only [Pi.neg_apply,Pi.add_apply,Pi.pow_apply]
      ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  rw [smallMeasure,he]
  simp only [g,mul_one,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add,Real.exp_zero]
  linarith [mul_nonneg (by positivity : 0 ≤ d^2+2*d+2) (Real.exp_pos (-d)).le]

def ampBound (B : Bulk ℝ) := |unitCost B| * (|a₀ B| + |c₀ B|)

theorem small_estimate (B : Bulk ℝ) {u : ℝ} (hu : u ∈ Set.Ioc (0:ℝ) 1) :
    ‖smallAmp B u‖ ≤ ampBound B * u^2 := by
  have hp := hu.1
  rw [smallAmp,Complex.norm_real,Real.norm_eq_abs,abs_mul,ampBound,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sub _ _).trans
  rw [add_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos hp]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hp.le hu.2 (by decide : 2 ≤ 5)) (abs_nonneg _)) _

end PlanarLJ.Spectral
