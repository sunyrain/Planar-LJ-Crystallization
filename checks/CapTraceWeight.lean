import CapTraceBoundary
import CapFlatAE
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Trace

open Classical Metric
variable {B : Bulk ℝ} {c : Pt → ℝ} {Y : ℕ → Layer} {μ : Measure Pt} {A D : Set Pt}
  {q : ℝ}

open Rim Push.Chain

variable {f : Pt → ℝ} {V : View}

def weightedCost (μ : Measure Pt) (f : Pt → ℝ) := μ.withDensity (fun x => ENNReal.ofReal (f x))

theorem cost_ac (μ : Measure Pt) (f : Pt → ℝ) : weightedCost μ f ≪ μ :=
  withDensity_absolutelyContinuous _ _

theorem cost_finite (hf : Integrable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    IsFiniteMeasure (weightedCost μ f) := by
  refine ⟨?_⟩
  rw [weightedCost,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf hn]
  exact ENNReal.ofReal_lt_top

theorem cost_set (hf : Integrable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) (hA : MeasurableSet A) :
    (weightedCost μ f).real A = ∫ x in A, f x ∂μ := by
  rw [Measure.real,weightedCost,withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal hf.restrict (ae_restrict_of_ae hn),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hn))]

theorem Density.small_ball [IsFiniteMeasure μ] (h : Density μ V 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), μ.real (closedBall V.p r) ≤ 24*r := by
  unfold Density at h
  have ht := h.comp (zoom (by norm_num : (0:ℝ) < 12))
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const (show (1:ℝ) < 2 by norm_num)]
    with r hr hh
  change 0 < r at hr
  change μ.real (square V (12*r))/(12*r) < 2 at hh
  rw [div_lt_iff₀ (by positivity)] at hh
  have hm : closedBall V.p r ⊆ square V (12*r) :=
    (closedBall_subset_closedBall (by linarith only [hr] : r ≤ 3*r)).trans (square_large V r)
  exact (measureReal_mono hm).trans (by linarith only [hh])

/-- Changing a surface measure by a spatially varying weight costs
exactly its point value in the aligned-square density. -/
theorem Density.weighted [IsFiniteMeasure μ] (h : Density μ V 1)
    (hf : Integrable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) (hd : Differentiates μ f V.p) :
    Density (weightedCost μ f) V (f V.p) := by
  let W := weightedCost μ f
  have ht : Tendsto (fun r => (W.real (square V r) - f V.p * μ.real (square V r))/r)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [self_mem_nhdsWithin,h.small_ball,hd (δ/48) (by positivity)]
      with r hr h₁ h₂
    change 0 < r at hr
    have he : f V.p * μ.real (square V r) = ∫ _ in square V r, f V.p ∂μ := by
      rw [setIntegral_const,smul_eq_mul,mul_comm]
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hr,div_lt_iff₀ hr,
      show W.real (square V r) = _ from cost_set hf hn (square_closed _ _).measurableSet,
      he,← integral_sub hf.restrict (integrable_const _)]
    have hi := (hf.sub (integrable_const (f V.p))).abs
    apply lt_of_le_of_lt abs_integral_le_integral_abs
    apply lt_of_le_of_lt (setIntegral_mono_set hi.integrableOn (Eventually.of_forall
      fun _ => abs_nonneg _) (Filter.Eventually.of_forall (square_contained V r)))
    exact h₂.trans_lt (by linarith only [mul_le_mul_of_nonneg_left h₁ hδ.le,mul_pos hδ hr])
  unfold Density at *
  have hz := ht.add (h.const_mul (f V.p))
  rw [mul_one,zero_add] at hz
  apply hz.congr'
  filter_upwards with r
  dsimp only [W]
  ring

end Trace

end PlanarLJ.Cap
