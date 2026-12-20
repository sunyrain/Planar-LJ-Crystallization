import SignModel
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Wave

theorem jetAtom_diff (z : ℂ) (j : ℕ) (s : ℝ) :
    HasDerivAt (jetAtom z j) (jetAtom z (j+1) s) s := by
  have hd : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s))
  apply (((hd.const_mul z).cexp).const_mul (z^j)).congr_deriv
  rw [jetAtom,pow_succ]
  ring

end Wave

/-- The j-th weighted derivative uses one multiplier for both Gaussians
in a transform pair. The frequency band, including its dual, is bounded. -/
def wavePower (j : ℕ) (z : ℂ) (s : ℝ) :=
  jetAtom ((rate:ℂ)-Real.pi*z) j s

theorem wavePower_diff (j : ℕ) (z a : ℂ) (s : ℝ) :
    HasDerivAt (fun t => a * wavePower j z t) (a * wavePower (j+1) z s) s :=
  (Wave.jetAtom_diff ((rate:ℂ)-Real.pi*z) j s).const_mul a

theorem wavePower_bound {z : ℂ} (hz : ‖z‖ ≤ 4) {s t : ℝ}
    (ht : |t| ≤ s) (j : ℕ) :
    ‖wavePower j z t‖ ≤ 18^j * Real.exp (18*s) := by
  have hr : ‖(rate:ℂ)-Real.pi*z‖ ≤ 18 := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_of_nonneg rate_range.1,norm_mul,Complex.norm_of_nonneg Real.pi_pos.le]
    nlinarith [Real.pi_lt_four,Real.pi_pos,rate_range.2]
  rw [wavePower,jetAtom,norm_mul,norm_pow,Complex.norm_exp]
  apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr _) _ (Real.exp_pos _).le (by positivity)
  apply Real.exp_le_exp.mpr
  apply (le_abs_self _).trans
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul hr ht (abs_nonneg _) (by norm_num)

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {a z : α → ℂ}

def waveMoment (μ : Measure α) (a z : α → ℂ) (j : ℕ) (s : ℝ) :=
  (∫ x, a x * wavePower j (z x) s ∂μ).re

theorem waveMoment_zero (μ : Measure α) (a z : α → ℂ) (s : ℝ) :
    waveMoment μ a z 0 s = Real.exp (rate*s) * values μ a z s := by
  have he (v : ℂ) : wavePower 0 v s = ↑(Real.exp (rate*s)) * atom v s := by
    rw [wavePower,jetAtom,pow_zero,one_mul,Complex.ofReal_exp,atom,← Complex.exp_add,
      Complex.ofReal_mul]
    congr 1
    ring
  unfold waveMoment values mix
  simp_rw [he,mul_left_comm (a _) (↑(Real.exp (rate*s)))]
  rw [integral_const_mul,Complex.re_ofReal_mul]

variable (h : Admissible μ a z) (hz : ∀ᵐ x ∂μ, ‖z x‖ ≤ 4)
include h

theorem wavePower_meas (j : ℕ) (s : ℝ) :
    AEStronglyMeasurable (fun x => a x * wavePower j (z x) s) μ := by
  have ha := h.ma
  have hv := h.mz
  unfold wavePower jetAtom
  fun_prop

include hz

theorem wavePower_int (j : ℕ) (s : ℝ) :
    Integrable (fun x => a x * wavePower j (z x) s) μ := by
  apply (h.mass.norm.mul_const (18^j * Real.exp (18*|s|))).mono' (wavePower_meas h _ _)
  filter_upwards [hz] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (wavePower_bound hx le_rfl _) (norm_nonneg _)

theorem waveMoment_diff (j : ℕ) (s : ℝ) :
    HasDerivAt (waveMoment μ a z j) (waveMoment μ a z (j+1) s) s := by
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => a x * wavePower j (z x) t)
    (F' := fun t x => a x * wavePower (j+1) (z x) t)
    (by norm_num : (0:ℝ) < 1) (Eventually.of_forall (wavePower_meas h j))
    (wavePower_int h hz j s) (wavePower_meas h (j+1) s)
    (bound := fun x => ‖a x‖*(18^(j+1)*Real.exp (18*(|s|+1))))
    (by
      filter_upwards [hz] with x hx t ht
      rw [Metric.mem_ball,Real.dist_eq] at ht
      have he : |t| ≤ |s|+1 := by linarith [abs_sub_abs_le_abs_sub t s]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (wavePower_bound hx he _) (norm_nonneg _))
    (h.mass.norm.mul_const _)
    (Eventually.of_forall (fun x t _ => wavePower_diff j (z x) (a x) t))
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd.2

omit h hz in
theorem param_four (F : Frequencies) : ∀ᵐ x ∂F.μ, ‖F.param x‖ ≤ 4 := by
  filter_upwards [F.param_bound] with x hx
  linarith [hx.2]

omit h hz in
theorem partner_four {B : Bulk ℝ} (hb : B.correct) (F : Frequencies) :
    ∀ᵐ x ∂F.μ, ‖(partner B.b ∘ F.param) x‖ ≤ 4 := by
  filter_upwards [F.param_bound] with x hx
  have hl := hx.1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (F.param x)))
  rw [Function.comp_apply,partner,norm_div,norm_one,norm_mul,norm_pow,
    Complex.norm_of_nonneg hb.1.le,show B.b^2 = 3/4 by nlinarith [hb.2.1]]
  rw [div_le_iff₀ (by linarith)]
  linarith

end Interpolation

end PlanarLJ.Spectral
