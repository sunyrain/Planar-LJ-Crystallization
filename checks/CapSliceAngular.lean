import CapSliceFlux
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

open Body Quant
variable {K : Set Pt} {M t y : ℝ}

namespace Bound

theorem rows_lip (b : Bound K M) (h : Hex K) (y : ℝ) :
    LipschitzWith (rate M).toNNReal (fun s => rows K s y) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ b.rate_pos.le]
  exact b.rows_turn h y s t

theorem cum_base (b : Bound K M) (h : Hex K) (t : ℝ) :
    cum (rows K t) (-M) = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u hu
  exact b.rows_zero h t u ((show M ≤ -u by linarith only [show u ≤ -M from hu]).trans (neg_le_abs _))

end Bound

namespace Hex

private theorem avoid (a : ℝ) : ∀ᵐ u : ℝ, u ≠ a := by
  rw [ae_iff]
  simp

/-- At a fixed angle, almost every point of the row graph satisfies
the scalar continuity equation. Only the two tips and an a.e. null
set of spatial nondifferentiability points are dropped. -/
theorem rows_angular (h : Hex K) (t : ℝ) :
    ∀ᵐ u : ℝ, HasDerivAt (fun s => rows K s u) (deriv (angularFlux (moving K t)) u) t := by
  filter_upwards [(h.moved t).right_lipschitz.ae_differentiableAt_real,
    avoid (reach (moving K t)/2),avoid (-(reach (moving K t)/2))] with u hu h₁ h₂
  have hn : |u| ≠ reach (moving K t)/2 := by
    rcases le_total 0 u with hh|hh
    · rwa [abs_of_nonneg hh]
    rw [abs_of_nonpos hh]
    exact fun he => h₂ (neg_eq_iff_eq_neg.mp he)
  rcases lt_or_gt_of_ne hn with hi|hi
  · rw [flux_deriv hi hu]
    simpa only [right,add_sub_cancel_left,rows] using
      (h.right_deriv hi hu).sub_const (Real.sqrt 3*|u|)
  have he : HasDerivAt (angularFlux (moving K t)) 0 u := by
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually_const_lt hi] with v hv
    exact (h.moved t).flux_zero hv.le
  rw [he.deriv]
  apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [((h.continuous_reach.div_const 2).tendsto t).eventually_lt_const hi] with s hs
  exact le_antisymm (not_lt.mp (mt (h.moved s).width_support.mp hs.not_gt))
    (width_nonneg _ _)

/-- The derivative of the swept area below height `y`. The computation
uses translation of one-dimensional integrals of a Lipschitz flux,
so corners require no regularization. -/
theorem cum_deriv_angle (h : Hex K) (hy : |y| ≤ reach (moving K t)/2) :
    HasDerivAt (fun s => cum (rows K s) y)
      (((reach (moving K t))^2-(right (moving K t) y)^2-y^2)/2) t := by
  obtain ⟨M,b⟩ := h.bound
  obtain ⟨_,hl⟩ := (h.moved t).flux_lip
  have ha : -M ≤ y := (abs_le.mp (hy.trans (b.reach_le h t))).1
  have hh := differentiate_rows (a := -M) (b := y) (F := rows K) h.rows_continuous
    (b.rows_lip h) (ae_restrict_of_ae (h.rows_angular t))
  have he : reach (moving K t)/2 ≤ |-M| := by
    rw [abs_neg,abs_of_pos b.pos]
    exact b.reach_le h t
  rw [lip_integral hl ha,(h.moved t).flux_zero he,sub_zero,flux_inside hy] at hh
  have hf : (fun s => cum (rows K s) y) = fun s => ∫ u in Set.Ioc (-M) y, rows K s u := by
    funext s
    have hv := cum_sub (h.rows_target s).integrable (-M) y
    rwa [b.cum_base h,sub_zero,intervalIntegral.integral_of_le ha] at hv
  rw [hf]
  exact hh

end Hex
end PlanarLJ.Cap.Slice
