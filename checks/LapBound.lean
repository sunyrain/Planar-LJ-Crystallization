import LapTarget
import NumBulk
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Laplace

variable {p : ℤ} {t x : ℝ} {B : Bulk ℝ}

theorem M_nonneg (p : ℤ) (t : ℝ) : 0 ≤ M p t :=
  mul_nonneg (Real.exp_pos _).le (nonneg p 0 t)

theorem M_next (p : ℤ) (ht : 0 < t) : M (p+1) t ≤ M p t := by
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [J_eq,J_eq]
  apply integral_mono_ae (dens_int _ ht) (dens_int _ ht)
  filter_upwards [small_pos] with y hy
  simp only [dens,if_neg hy.1.ne',zpow_add₀ hy.1.ne',zpow_one]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (zpow_pos hy.1 _).le hy.2)
    (Real.exp_pos _).le

/-- A single recurrence suffices for every exponent, including the
endpoint p=-2. The loss d can be set to max(0,-p-2). -/
theorem M_bound (p : ℤ) (ht : 0 < t) {d : ℝ} (hd : 0 ≤ d)
    (hp : -(p:ℝ)-2 ≤ d) (hx : d < t) : M p t ≤ 1/(t-d) := by
  rw [le_div_iff₀ (sub_pos.mpr hx)]
  linarith only [scaled_first p ht,
    mul_le_mul_of_nonneg_right hp (M_nonneg (p+1) t),
    mul_le_mul_of_nonneg_left (M_next p ht) hd]

theorem M_large (ht : 90 ≤ t) (hp : -8 ≤ p) : M p t ≤ 1/84 := by
  have hp' : (-8:ℝ) ≤ p := by exact_mod_cast hp
  have h := M_bound p (by linarith : 0 < t) (show (0:ℝ) ≤ 6 by norm_num)
    (by linarith) (by linarith)
  exact h.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))

theorem monomial_large (ht : 90 ≤ t) (hp : -8 ≤ p) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x*M p t ∈ Set.Icc (0:ℝ) (1/84) :=
  ⟨mul_nonneg hx (M_nonneg _ _),
    (mul_le_of_le_one_left (M_nonneg _ _) hx').trans (M_large ht hp)⟩

theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

theorem amp_large (hb : B.correct) (b : Bool) {j : ℕ} (hj : j ≤ 1)
    (ht : 90 ≤ t) : |amp B b j t| ≤ (3.63:ℝ)^j*(1/84) := by
  obtain ⟨_,hq,ha,hc,hc'⟩ := scale_bounds hb
  have hp : -8 ≤ pA b - j := by cases b <;> simp [pA] <;> omega
  have hp' : -8 ≤ pC b - j := by cases b <;> simp [pC] <;> omega
  obtain ⟨ha₁,ha₂⟩ := monomial_large ht hp ha.le (hc.trans hc')
  obtain ⟨hc₁,hc₂⟩ := monomial_large ht hp' (ha.le.trans hc) hc'
  rw [amp,abs_mul,abs_mul,abs_pow,abs_neg,abs_of_pos (qScale_pos hb),sign_abs,mul_one]
  apply mul_le_mul (pow_le_pow_left₀ (qScale_pos hb).le hq j) _ (abs_nonneg _) (by positivity)
  rw [abs_le]
  constructor <;> linarith only [ha₁,ha₂,hc₁,hc₂]

end Laplace

end Interpolation

end PlanarLJ.Spectral
