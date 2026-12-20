import GaussExplicit
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- All derivatives on the positive half-line use the same integrable
amplitude. This includes the unbounded dual parameter at u=0. -/
def gaussPower (j : ℕ) (z : ℂ) (s : ℝ) := (-↑Real.pi*z)^j * atom z s

theorem gaussPower_diff (j : ℕ) (z a : ℂ) (s : ℝ) :
    HasDerivAt (fun t => a * gaussPower j z t) (a * gaussPower (j+1) z s) s := by
  have hd : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s))
  apply ((((hd.const_mul (-↑Real.pi*z)).cexp).const_mul ((-↑Real.pi*z)^j)).const_mul a).congr_deriv
  rw [gaussPower,pow_succ,atom]
  ring

theorem gaussPower_bound {C : ℝ} {z : ℂ} (hz : 0 < z.re) (hc : ‖z‖ ≤ C*z.re)
    {s u : ℝ} (hu : 0 < u) (hs : u ≤ s) (j : ℕ) :
    ‖gaussPower j z s‖ ≤ (|C|/u)^j * j.factorial := by
  let y := Real.pi*z.re*s
  have hy : 0 ≤ y := by have := hu.trans_le hs; unfold y; positivity
  have h0 : ‖-↑Real.pi*z‖ ≤ |C|/u * y := by
    rw [norm_mul,norm_neg,Complex.norm_of_nonneg Real.pi_pos.le]
    calc
      _ ≤ Real.pi * (|C| * z.re) := mul_le_mul_of_nonneg_left
        (hc.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hz.le)) Real.pi_pos.le
      _ = |C|/u*(Real.pi*z.re*u) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
  have he := Real.pow_div_factorial_le_exp y hy j
  rw [div_le_iff₀ (by positivity)] at he
  rw [gaussPower,norm_mul,norm_pow,atom_norm,show -Real.pi*z.re*s = -y by unfold y; ring,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  apply (pow_le_pow_left₀ (norm_nonneg _) h0 j).trans
  rw [mul_pow,mul_assoc,mul_comm (↑j.factorial:ℝ)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {a z : α → ℂ}
def moment (μ : Measure α) (a z : α → ℂ) (j : ℕ) (s : ℝ) :=
  (∫ x, a x * gaussPower j (z x) s ∂μ).re

theorem moment_zero (μ : Measure α) (a z : α → ℂ) : moment μ a z 0 = values μ a z := by
  ext
  simp [moment,values,mix,gaussPower]

variable (h : Admissible μ a z) (k : Sector μ z)
include h

theorem gaussPower_meas (j : ℕ) (s : ℝ) :
    AEStronglyMeasurable (fun x => a x * gaussPower j (z x) s) μ := by
  have ha := h.ma
  have hz := h.mz
  unfold gaussPower atom
  fun_prop

include k

theorem gaussPower_int (j : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => a x * gaussPower j (z x) s) μ := by
  obtain ⟨C,hc⟩ := k
  apply (h.mass.norm.mul_const ((|C|/s)^j * j.factorial)).mono' (gaussPower_meas h _ _)
  filter_upwards [h.pos,hc] with x hx hx'
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (gaussPower_bound hx hx' hs le_rfl _) (norm_nonneg _)

theorem moment_diff (j : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (moment μ a z j) (moment μ a z (j+1) s) s := by
  obtain ⟨C,hc⟩ := k
  have hk : Sector μ z := ⟨C,hc⟩
  have hu : 0 < s/2 := half_pos hs
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => a x * gaussPower j (z x) t)
    (F' := fun t x => a x * gaussPower (j+1) (z x) t)
    hu (Eventually.of_forall (gaussPower_meas h j)) (gaussPower_int h hk j hs)
    (gaussPower_meas h (j+1) s) (bound := fun x => ‖a x‖*((|C|/(s/2))^(j+1)*(j+1).factorial))
    (by
      filter_upwards [h.pos,hc] with x hx hx' t ht
      rw [Metric.mem_ball,Real.dist_eq,abs_lt] at ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (gaussPower_bound hx hx' hu (by linarith) _) (norm_nonneg _))
    (h.mass.norm.mul_const _)
    (Eventually.of_forall (fun x t _ => gaussPower_diff j (z x) (a x) t))
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd.2

theorem values_diff {s : ℝ} (hs : 0 < s) :
    HasDerivAt (values μ a z) (moment μ a z 1 s) s := by
  rw [← moment_zero]
  exact moment_diff h k 0 hs

end Interpolation

end PlanarLJ.Spectral
