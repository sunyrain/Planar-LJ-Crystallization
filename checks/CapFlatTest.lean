import CapFlat
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Push.Chain

open Smooth Classical
variable {μ : Measure Pt} {f g : Pt → ℝ} {x v : Pt} {K C : ℝ}

open scoped ContDiff
variable {r : ℝ}

/-- A test in coordinates centered at x and measured in units r. -/
def rescale (x : Pt) (r : ℝ) (f : Pt → ℝ) (y : Pt) := f (r⁻¹ • (y-x))

theorem rescale_test (hf : Test f) (x : Pt) (hr : 0 < r) :
    Test (rescale x r f) := by
  constructor
  · exact hf.smooth.comp (show ContDiff ℝ ∞ (fun y : Pt => r⁻¹ • (y-x)) by fun_prop)
  obtain ⟨S,hS,h₀⟩ := exists_compact_iff_hasCompactSupport.mpr hf.cpt
  refine exists_compact_iff_hasCompactSupport.mp
    ⟨_,hS.image (show Continuous (fun y : Pt => r • y+x) by fun_prop),fun y hy => h₀ _ ?_⟩
  intro h
  exact hy ⟨_,h,by simp only [smul_inv_smul₀ hr.ne',sub_add_cancel]⟩

theorem rescale_diff (hf : Test f) (x : Pt) (r : ℝ) (v y : Pt) :
    diff v (rescale x r f) y = r⁻¹ * rescale x r (diff v f) y := by
  have hs := ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul r⁻¹
  have hd := (hf.differentiable (r⁻¹ • (y-x))).hasFDerivAt.comp y hs
  change HasFDerivAt (rescale x r f) _ y at hd
  rw [diff,hd.fderiv]
  simp [diff,rescale]

theorem rescale_integral (f : Pt → ℝ) (x : Pt) (hr : 0 < r) :
    (∫ y, rescale x r f y) = r^2 * ∫ y, f y := by
  have hrk : Module.finrank ℝ Pt = 2 := by simp [Pt,Module.finrank_prod]
  unfold rescale
  rw [integral_sub_right_eq_self (fun y => f (r⁻¹ • y)) x,
    Measure.integral_comp_smul_of_nonneg volume f _ (hR := inv_nonneg.mpr hr.le),
    hrk,inv_pow,inv_inv,smul_eq_mul]

theorem rescale_norm (x y : Pt) (hr : 0 < r) :
    ‖r⁻¹ • (y-x)‖ = dist y x / r := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),dist_eq_norm,div_eq_inv_mul]

theorem rescale_abs_diff (hf : Test f) (x : Pt) (hr : 0 < r) (v : Pt) :
    (∫ y, |diff v (rescale x r f) y|) = r * ∫ y, |diff v f y| := by
  simp_rw [rescale_diff hf,abs_mul,abs_of_pos (inv_pos.mpr hr)]
  rw [integral_const_mul]
  change r⁻¹ * (∫ y, rescale x r (fun z => |diff v f z|) y) = _
  rw [rescale_integral _ _ hr]
  field_simp

end Push.Chain

end PlanarLJ.Cap
