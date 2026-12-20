import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import CapKernel
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

open FourierTransform

def radial (f : ℝ → ℝ) (z : ℂ) : ℂ := ↑(f (norm2 (z.re,z.im)))

/-- Normalization of the Fourier transform on the physical plane. -/
def physical (b : ℝ) (V : ℝ → ℝ) (s : ℝ) := b*V (b^2*s)

/-- Pass from the complex Fourier transform on the Euclidean plane to the
real cosine integral on the coordinate product used by the model. -/
theorem inverse_cosine {H W : ℝ → ℝ}
    (hc : Continuous (radial H)) (hi : Integrable (radial H))
    (hw : Integrable (fun ξ : Pt => W (norm2 ξ)) volume)
    (he : 𝓕 (radial H) = radial W) (x y : Pt) :
    cosineKernel (fun ξ => W (norm2 ξ)) x y = H (d2 x y) := by
  have hm := Complex.volume_preserving_equiv_real_prod
  have hiw : Integrable (radial W) :=
    ((hm.integrable_comp hw.1).mpr hw).ofReal
  let w := asComplex (csub x y)
  let G := fun z : ℂ => Complex.exp (↑(2*Real.pi*inner ℝ z w)*Complex.I) * radial W z
  have hiG : Integrable G := by
    refine hiw.norm.mono' ?_ (Eventually.of_forall fun z => ?_)
    · have he' : Continuous (fun z => Complex.exp (↑(2*Real.pi*inner ℝ z w)*Complex.I)) := by
        fun_prop
      exact he'.aestronglyMeasurable.mul hiw.1
    · rw [show G z = _ * radial W z from rfl,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  have he' : (∫ z, G z) = radial H w := by
    have hh := congrFun (hc.fourier_inversion hi (by rwa [he])) w
    rw [he,Real.fourierIntegralInv_eq'] at hh
    exact hh
  have heq : ∀ z : ℂ, wave (fun ξ => W (norm2 ξ)) x y (Complex.measurableEquivRealProd z)
      = RCLike.re (G z) := by
    intro z
    change W (norm2 (z.re,z.im)) * Real.cos (angle (z.re,z.im) x - angle (z.re,z.im) y) =
      (G z).re
    have ha : angle (z.re,z.im) x - angle (z.re,z.im) y = 2*Real.pi*inner ℝ z w := by
      rw [Complex.inner]
      simp [w,asComplex,csub,angle,dot]
      ring
    rw [ha]
    simp only [G,radial,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.exp_ofReal_mul_I_re]
    exact mul_comm _ _
  unfold cosineKernel
  rw [← hm.integral_comp Complex.measurableEquivRealProd.measurableEmbedding]
  simp_rw [heq]
  rw [integral_re hiG,he']
  rfl

/-- Appendix A.4 in the covolume-one coordinates, s = b ‖w‖².
The complex parameter z is k - i t. -/
theorem damped_wave {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) (w : ℂ) :
    𝓕 (fun v : ℂ => Complex.exp (-(↑Real.pi * b * z) * (‖v‖ : ℂ)^2)) w =
    1 / (b*z) * Complex.exp (-↑Real.pi * (b*(‖w‖ : ℂ)^2) / (b^2*z)) := by
  have hp : 0 < (↑Real.pi * b * z : ℂ).re := by
    simp [Complex.mul_re,Real.pi_pos,hb,hz]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hz' : z ≠ 0 := by rintro rfl; simp at hz
  rw [fourierIntegral_gaussian_innerProductSpace hp, _root_.Complex.finrank_real_complex]
  norm_num
  congr 1
  · field_simp
  · congr 1
    field_simp
    try ring

end PlanarLJ.Spectral
