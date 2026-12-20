import CapSmooth
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open scoped ContDiff Convolution

namespace Smooth

/-- A smooth transition confined to the squared radii from 1 to 2. -/
def ramp (s : ℝ) := Real.smoothTransition (s-1)
def slope (r s : ℝ) := ramp (s/r^2) / s
def radiusSq (x : Pt) := x.1^2+x.2^2
def bump (r : ℝ) (x : Pt) := 2 * deriv ramp (radiusSq x/r^2) / r^2

variable {r a b : ℝ} {x : Pt}

theorem ramp_smooth : ContDiff ℝ ∞ ramp :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem ramp_zero {s : ℝ} (h : s ≤ 1) : ramp s = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

theorem ramp_one {s : ℝ} (h : 2 ≤ s) : ramp s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem ramp_deriv (s : ℝ) : HasDerivAt ramp (deriv ramp s) s :=
  ((contDiff_infty_iff_deriv.mp ramp_smooth).1 s).hasDerivAt

theorem slope_smooth (hr : 0 < r) : ContDiff ℝ ∞ (slope r) := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  by_cases h : s = 0
  · subst s
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show (0:ℝ) < r^2 by positivity)] with t ht
    rw [slope,ramp_zero ((div_le_one (by positivity)).mpr ht.le),zero_div]
  unfold slope
  exact (ramp_smooth.contDiffAt.comp s (contDiffAt_id.div_const (r^2))).div contDiffAt_id h

theorem slope_rule (hr : 0 < r) (s : ℝ) :
    slope r s + s * deriv (slope r) s = deriv ramp (s/r^2) / r^2 := by
  have hi : (fun t => t * slope r t) = fun t => ramp (t/r^2) := by
    ext t
    by_cases h : t = 0
    · simp [h,ramp_zero (by norm_num : (0:ℝ) ≤ 1)]
    rw [slope,mul_div_cancel₀ _ h]
  have h₁ := (hasDerivAt_id' s).mul
    (((contDiff_infty_iff_deriv.mp (slope_smooth hr)).1 s).hasDerivAt)
  have h₂ := (ramp_deriv (s/r^2)).comp s ((hasDerivAt_id' s).div_const (r^2))
  change HasDerivAt (fun t => t * slope r t) _ s at h₁
  rw [hi] at h₁
  simpa only [one_mul,mul_one_div] using h₁.unique h₂

theorem radius_norm (x : Pt) : ‖x‖^2 ≤ radiusSq x := by
  rw [Prod.norm_def]
  unfold radiusSq
  rcases max_choice ‖x.1‖ ‖x.2‖ with h|h <;>
    rw [h,Real.norm_eq_abs,sq_abs] <;> nlinarith

theorem bump_nonneg (r : ℝ) (x : Pt) : 0 ≤ bump r x := by
  have hm : Monotone ramp := fun _ _ h => Real.smoothTransition.monotone (sub_le_sub h le_rfl)
  exact div_nonneg (mul_nonneg (by norm_num) hm.deriv_nonneg) (sq_nonneg _)

theorem bump_zero (hr : 0 < r) (hx : 2*r ≤ ‖x‖) : bump r x = 0 := by
  have hh : 2 < radiusSq x/r^2 := (lt_div_iff₀ (by positivity)).mpr (by
    nlinarith only [radius_norm x,pow_le_pow_left₀ (by positivity) hx 2,sq_pos_of_pos hr])
  have h₁ : ramp =ᶠ[𝓝 (radiusSq x/r^2)] fun _ => 1 :=
    (lt_mem_nhds hh).mono fun _ h => ramp_one (le_of_lt h)
  rw [bump,h₁.deriv_eq,deriv_const,mul_zero,zero_div]

theorem bump_test (hr : 0 < r) : Test (bump r) := by
  constructor
  · have hd := (contDiff_infty_iff_deriv.mp ramp_smooth).2
    have hq : ContDiff ℝ ∞ radiusSq := by unfold radiusSq; fun_prop
    exact (contDiff_const.mul (hd.comp (hq.div_const (r^2)))).div_const _
  refine exists_compact_iff_hasCompactSupport.mp
    ⟨Metric.closedBall 0 (2*r),isCompact_closedBall _ _,fun y hy => bump_zero hr ?_⟩
  simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hy
  exact hy.le

def mass := ∫ x, bump 1 x

theorem mass_pos : 0 < mass := by
  obtain ⟨s,hs,h⟩ := exists_hasDerivAt_eq_slope ramp (deriv ramp)
    (by norm_num : (1:ℝ) < 2) ramp_smooth.continuous.continuousOn (fun t _ => ramp_deriv t)
  have he : deriv ramp s = 1 := by
    rw [h,ramp_one le_rfl,ramp_zero le_rfl]
    norm_num
  have hpos : 0 ≤ s := by linarith [hs.1]
  refine (bump_test zero_lt_one).smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (bump_test zero_lt_one).cpt (bump_nonneg _) (x := (Real.sqrt s,0)) ?_
  norm_num [bump,radiusSq,Real.sq_sqrt hpos,he]

theorem sq_scale (t : ℝ) (x : Pt) : radiusSq (t • x) = t^2 * radiusSq x := by
  simp only [radiusSq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem bump_mass (hr : 0 < r) : (∫ x, bump r x) = mass := by
  have he : bump r = fun x => bump 1 (r⁻¹ • x) / r^2 := by
    ext x
    simp only [bump,sq_scale,one_pow,div_one,inv_pow,← div_eq_inv_mul]
  have hrk : Module.finrank ℝ Pt = 2 := by
    simp [Pt,Module.finrank_prod]
  rw [he,integral_div,Measure.integral_comp_smul_of_nonneg volume (bump 1) _ (hR := inv_nonneg.mpr hr.le),
    hrk,inv_pow,inv_inv,smul_eq_mul,mul_div_cancel_left₀ _ (pow_ne_zero _ hr.ne')]
  rfl

end Smooth

end PlanarLJ.Cap
