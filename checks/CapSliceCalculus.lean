import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open MeasureTheory Filter Topology
noncomputable section
namespace PlanarLJ.Cap.Slice

variable {f g : ℝ → ℝ} {a b d : ℝ}

/-- In differentiating the product it suffices for the second factor
to be continuous if the first factor vanishes at the point. -/
theorem deriv_zero_mul (hf : HasDerivAt f d a) (ha : f a = 0) (hg : ContinuousAt g a) :
    HasDerivAt (fun t => f t*g t) (d*g a) a := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have h := hf.mul (hg.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ)))
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp only [slope_def_field,ha,zero_mul,sub_zero]
  ring

private theorem integral_shift_deriv (hc : Continuous g) (a b : ℝ) :
    HasDerivAt (fun t => ∫ y in a..b, g (y+t)) (g b-g a) 0 := by
  let F := fun t => ∫ y in (0:ℝ)..t, g y
  have hd (u : ℝ) : HasDerivAt F (g u) u :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hh (u : ℝ) : HasDerivAt (fun t => F (u+t)) (g u) 0 := by
    have he : HasDerivAt (fun t => u+t) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add u
    simpa only [add_zero,mul_one,Function.comp_def] using
      (hd (u+0)).comp 0 he
  have he : (fun t => ∫ y in a..b, g (y+t)) = fun t => F (b+t)-F (a+t) := by
    funext t
    rw [intervalIntegral.integral_comp_add_right,eq_sub_iff_add_eq,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  rw [he]
  exact (hh b).sub (hh a)

open scoped NNReal

/-- Differentiate over a fixed finite interval, with a single
Lipschitz estimate in the parameter. -/
theorem differentiate_rows {F : ℝ → ℝ → ℝ} {C : ℝ≥0} {t : ℝ}
    (hc : ∀ t, Continuous (F t)) (hl : ∀ y, LipschitzWith C (fun u => F u y))
    (hd : ∀ᵐ y ∂volume.restrict (Set.Ioc a b), HasDerivAt (fun u => F u y) (deriv g y) t) :
    HasDerivAt (fun u => ∫ y in Set.Ioc a b, F u y) (∫ y in Set.Ioc a b, deriv g y) t := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hi : Integrable (F t) μ :=
    (hc t).integrableOn_Ioc
  have hm : Integrable (fun _ => (C:ℝ)) μ :=
    integrableOn_const (measure_mono Set.Ioc_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top |>.ne)
  refine (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := F) (F' := deriv g) (bound := fun _ => (C:ℝ)) (μ := μ) (x₀ := t) one_pos
    (Eventually.of_forall (fun x => (hc x).aestronglyMeasurable)) hi
    (measurable_deriv g).aestronglyMeasurable ?_ hm hd).2
  exact Eventually.of_forall (fun y => by rw [Real.nnabs_coe]; exact (hl y).lipschitzOnWith)

/-- A one-dimensional FTC for Lipschitz functions. Translating the
integration interval identifies the integral of the a.e. derivative
with the endpoint difference. -/
theorem lip_integral {C : ℝ≥0} (h : LipschitzWith C g) (hab : a ≤ b) :
    (∫ y in Set.Ioc a b, deriv g y) = g b-g a := by
  let F := fun t y => g (y+t)
  have hl (y : ℝ) : LipschitzWith C (fun u => F u y) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    exact (h.dist_le_mul (y+s) (y+t)).trans_eq (by rw [dist_add_left])
  have hd : ∀ᵐ y ∂volume.restrict (Set.Ioc a b),
      HasDerivAt (fun u => F u y) (deriv g y) 0 := by
    filter_upwards [ae_restrict_of_ae h.ae_differentiableAt_real] with y hy
    have hu : HasDerivAt (fun t => y+t) 1 (0:ℝ) := (hasDerivAt_id' 0).const_add y
    have hv : HasDerivAt g (deriv g y) (y+0) := by rw [add_zero]; exact hy.hasDerivAt
    simpa only [F,mul_one,Function.comp_def] using hv.comp 0 hu
  have hh := differentiate_rows (F:=F) (fun t => h.continuous.comp (continuous_id.add
    (continuous_const (y:=t)))) hl hd
  have hv := integral_shift_deriv h.continuous a b
  simp only [intervalIntegral.integral_of_le hab] at hv
  exact hh.unique hv

end PlanarLJ.Cap.Slice
