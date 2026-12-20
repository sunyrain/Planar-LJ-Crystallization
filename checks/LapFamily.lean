import NumBulk
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Laplace

/-- In the variable y=1/u the moments indexed by p are M_{-p-2}.
Positive and negative integer powers share the same endpoint convention. -/
def dens (p : ℤ) (t y : ℝ) :=
  if y = 0 then 0 else y^p * Real.exp (-t/y)

def integrand (p : ℤ) (m : ℕ) (t y : ℝ) := (1-y)^m * dens p t y
def L (p : ℤ) (m : ℕ) (t : ℝ) := ∫ y, integrand p m t y ∂smallMeasure
def J (p : ℤ) (t : ℝ) := L p 0 t
def M (p : ℤ) (t : ℝ) := Real.exp t * J p t

variable {t y : ℝ}

theorem dens_cont (p : ℤ) (ht : 0 < t) : ContinuousOn (dens p t) (Set.Icc 0 1) := by
  intro y hy
  by_cases he : y = 0
  · subst y
    rw [← continuousWithinAt_diff_self,Set.Icc_diff_left,ContinuousWithinAt,
      nhdsWithin_Ioc_eq_nhdsGT zero_lt_one,show dens p t 0 = 0 by simp [dens]]
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(-p):ℝ) t ht).comp
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Function.comp_apply,Real.rpow_intCast,inv_zpow,zpow_neg,inv_inv,← div_eq_mul_inv,
      dens,if_neg (Set.mem_Ioi.mp hy).ne']
  have hc : ContinuousAt (fun y : ℝ => y^p * Real.exp (-t/y)) y :=
    (hasDerivAt_zpow p y (Or.inl he)).continuousAt.mul
      ((continuousAt_const.div continuousAt_id he).rexp)
  apply ContinuousAt.continuousWithinAt
  apply hc.congr
  filter_upwards [eventually_ne_nhds he] with z hz
  rw [dens,if_neg hz]

theorem integrand_cont (p : ℤ) (m : ℕ) (ht : 0 < t) :
    ContinuousOn (integrand p m t) (Set.Icc 0 1) :=
  ((continuousOn_const.sub continuousOn_id).pow _).mul (dens_cont p ht)

theorem integrand_int (p : ℤ) (m : ℕ) (ht : 0 < t) :
    Integrable (integrand p m t) smallMeasure :=
  (integrand_cont p m ht).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem integrand_nn (p : ℤ) (m : ℕ) (t : ℝ) (hy : y ∈ Set.Ioc (0:ℝ) 1) :
    0 ≤ integrand p m t y := by
  have h₁ := sub_nonneg.mpr hy.2
  have h₀ := hy.1
  rw [integrand,dens,if_neg h₀.ne']
  exact mul_nonneg (pow_nonneg h₁ _) (mul_nonneg (zpow_pos h₀ _).le (Real.exp_pos _).le)

theorem nonneg (p : ℤ) (m : ℕ) (t : ℝ) : 0 ≤ L p m t :=
  integral_nonneg_of_ae (small_pos.mono fun _ hy => integrand_nn p m t hy)

theorem decreases (p : ℤ) (m : ℕ) (ht : 0 < t) : L p (m+1) t ≤ L p m t := by
  apply integral_mono_ae (integrand_int _ _ ht) (integrand_int _ _ ht)
  filter_upwards [small_pos] with y hy
  rw [show integrand p (m+1) t y = (1-y)*integrand p m t y by unfold integrand; rw [pow_succ]; ring]
  exact mul_le_of_le_one_left (integrand_nn _ _ _ hy) (by linarith [hy.1])

theorem J_eq (p : ℤ) (t : ℝ) : J p t = ∫ y, dens p t y ∂smallMeasure := by
  simp [J,L,integrand]

theorem dens_int (p : ℤ) (ht : 0 < t) : Integrable (dens p t) smallMeasure :=
  (dens_cont p ht).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem dens_diff (p : ℤ) (t : ℝ) (hy : 0 < y) :
    HasDerivAt (fun s => dens p s y) (-dens (p-1) t y) t := by
  simp only [dens,if_neg hy.ne',zpow_sub_one₀ hy.ne']
  apply (((hasDerivAt_id' t).neg.div_const y).exp.const_mul (y^p)).congr_deriv
  simp only [Pi.neg_apply]
  ring

theorem J_diff (p : ℤ) (ht : 0 < t) : HasDerivAt (J p) (-J (p-1) t) t := by
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := dens p) (F' := fun s => -dens (p-1) s)
    (half_pos ht) ((eventually_gt_nhds ht).mono (fun _ hs => (dens_int p hs).1))
    (dens_int p ht) (dens_int (p-1) ht).neg.1
    (bound := dens (p-1) (t/2))
    (by
      filter_upwards [small_pos] with y hy s hs
      rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hs
      rw [Pi.neg_apply,norm_neg,Real.norm_eq_abs,dens,dens,if_neg hy.1.ne',if_neg hy.1.ne',
        abs_of_pos (mul_pos (zpow_pos hy.1 _) (Real.exp_pos _))]
      exact mul_le_mul_of_nonneg_left (Real.exp_monotone
        (div_le_div_of_nonneg_right (by linarith) hy.1.le)) (zpow_pos hy.1 _).le)
    (dens_int (p-1) (half_pos ht))
    (small_pos.mono (fun _ hy s _ => dens_diff p s hy.1))
  rw [funext (J_eq p),J_eq,← integral_neg]
  exact hi.2

end Laplace

end Interpolation

end PlanarLJ.Spectral
