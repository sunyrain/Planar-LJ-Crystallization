import InterpFast
import InterpSinc
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- An error dominated by P near a node does not affect either coordinate.
The bound may omit the node itself. Continuity supplies its value. -/
theorem absorb {n : ℤ} (hm : Mark n) {f g : ℝ → ℝ} {x y C : ℝ}
    (hf : ContinuousAt f (n:ℝ)) (hg : DataAt n g x y)
    (he : ∀ᶠ s in 𝓝[≠] (n:ℝ), |f s - g s| ≤ C * principal s) :
    DataAt n f x y := by
  obtain ⟨hp,hd⟩ := principal_node (mark_node hm)
  have hv : f n - g n = 0 := by
    have ha := (hf.sub hg.slope.continuousAt).continuousWithinAt
      (s := ({(n:ℝ)}:Set ℝ)ᶜ)
    have ht := (show ContinuousAt (fun s => C * principal s) (n:ℝ) from continuousAt_const.mul hd.continuousAt).continuousWithinAt
      (s := ({(n:ℝ)}:Set ℝ)ᶜ)
    have hlim : Tendsto (fun s => C*principal s) (𝓝[≠] (n:ℝ)) (𝓝 0) := by
      simpa [ContinuousWithinAt,hp] using ht
    exact tendsto_nhds_unique ha (squeeze_zero_norm'
      (by simpa only [Real.norm_eq_abs] using he) hlim)
  have hh : HasDerivAt (fun s => f s - g s) 0 (n:ℝ) := by
    rw [hasDerivAt_iff_tendsto_slope]
    have ht : Tendsto (fun s => C * ‖_root_.slope principal (n:ℝ) s‖)
        (𝓝[≠] (n:ℝ)) (𝓝 0) := by
      simpa only [norm_zero,mul_zero] using
        ((hasDerivAt_iff_tendsto_slope.mp hd).norm.const_mul C)
    apply squeeze_zero_norm' _ ht
    filter_upwards [he] with s hs
    rw [Real.norm_eq_abs,Real.norm_eq_abs,slope_def_field,slope_def_field,hv,hp,sub_zero,
      sub_zero,abs_div,abs_div,abs_of_nonneg (principal_nonneg s),← mul_div_assoc]
    exact div_le_div_of_nonneg_right hs (abs_nonneg _)
  refine ⟨(sub_eq_zero.mp hv).trans hg.val,?_⟩
  have hh' := hh.add hg.slope
  simpa only [Pi.add_def,sub_add_cancel,zero_add] using hh'

def cardinal (n : ℤ) (s : ℝ) :=
  fastC (n%36) s * Real.sinc (Real.pi/36*(s-n))^2

theorem cardinal_eq {n : ℤ} (hm : Mark n) {s : ℝ} (hs : s ≠ n) :
    cardinal n s = principal s / (s-n)^2 := by
  have ha : 0 < Real.pi/36 := by positivity
  have hx := sub_ne_zero.mpr hs
  rw [cardinal,Real.sinc_of_ne_zero (mul_ne_zero ha.ne' hx)]
  have he : principal s = (2 * Real.sin (φ (n%36) s))^2 * cof (n%36) s :=
    (Finset.mul_prod_erase _ _ hm).symm
  rw [he,phase_at,Real.sin_add_int_mul_pi,fastC,mul_pow (2:ℝ),mul_pow ((-1:ℝ)^_)]
  have hu : ((-1:ℝ)^(n/36))^2 = 1 := by
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul]
    norm_num
  rw [hu]
  field_simp
  ring

theorem cardinal_data (n : ℤ) (x y : ℝ) :
    DataAt n (fun s => (x + (s-n)*y)*cardinal n s) x y := by
  have hc : cardinal n n = Q n := by simp [cardinal,Q]
  have hd : HasDerivAt (cardinal n) (Q n * Δ n) (n:ℝ) := by
    apply ((fastC_diff n).fun_mul (sinc_sq n)).congr_deriv
    simp
  have ha := ((((hasDerivAt_id' (n:ℝ)).sub_const (n:ℝ)).mul_const y).const_add x)
  refine ⟨by rw [hc]; ring,(ha.fun_mul hd).congr_deriv ?_⟩
  simp only [hc]
  ring

theorem separated {n m : ℤ} (hm : n ≠ m) {s : ℝ} (hs : |s-n| < 1/2) :
    1/2 ≤ |s-m| := by
  linarith only [node_distance hm,abs_sub_le (n:ℝ) s m,abs_sub_comm (n:ℝ) s,hs]

end Interpolation

end PlanarLJ.Spectral
