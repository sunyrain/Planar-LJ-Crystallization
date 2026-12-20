import CapCalRaw
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

open scoped Convolution

variable {T : Pt → Pt} {f : Pt → ℝ} {C : ℝ}

def gradientMass (n : ℕ) := ∫ x, ‖fderiv ℝ (kernel n) x‖

private theorem smooth_scalar (hi : LocallyIntegrable f volume) (n : ℕ) :
    ContDiff ℝ ∞ (Push.Chain.avg n f) :=
  (kernel_test n).cpt.contDiff_convolution_right mult hi (kernel_test n).smooth

theorem scalar_formula (hi : LocallyIntegrable f volume) (n : ℕ) (x v : Pt) :
    fderiv ℝ (Push.Chain.avg n f) x v = ∫ y, f y * diff v (kernel n) (x-y) := by
  have h := kernel_test n
  have h₁ := h.cpt.hasFDerivAt_convolution_right mult hi (h.smooth.of_le (by simp)) x
  unfold Push.Chain.avg mix
  rw [h₁.fderiv,convolution_precompR_apply mult hi
    (h.cpt.fderiv ℝ) (h.smooth.continuous_fderiv (by simp))]
  rfl

theorem kernel_int (hi : LocallyIntegrable f volume) {w : Pt → ℝ} (hw : Test w) (x : Pt) :
    Integrable (fun y => f y * w (x-y)) :=
  hw.cpt.convolutionExists_right mult hi hw.smooth.continuous x

private theorem scalar_bound (hi : LocallyIntegrable f volume) (hb : ∀ x, ‖f x‖ ≤ C)
    (n : ℕ) (x v : Pt) :
    ‖fderiv ℝ (Push.Chain.avg n f) x v‖ ≤ C * gradientMass n * ‖v‖ := by
  let D := fun y => ‖fderiv ℝ (kernel n) y‖
  have hj : Integrable D := ((kernel_test n).smooth.continuous_fderiv (by simp)).norm
    |>.integrable_of_hasCompactSupport ((kernel_test n).cpt.fderiv ℝ).norm
  have he : C * gradientMass n * ‖v‖ = ∫ y, C * (D (x-y) * ‖v‖) := by
    rw [integral_const_mul,integral_mul_const,integral_sub_left_eq_self,mul_assoc]
    rfl
  rw [scalar_formula hi,he]
  apply norm_integral_le_of_norm_le (((hj.comp_sub_left x).mul_const _).const_mul _)
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul (hb y) ((fderiv ℝ (kernel n) (x-y)).le_opNorm v) (norm_nonneg _)
    ((norm_nonneg _).trans (hb y))

namespace BoundedMap

theorem smooth (H : BoundedMap T C) (n : ℕ) :
    ContDiff ℝ ∞ (mollify n T) :=
  (smooth_scalar H.local_fst n).prodMk (smooth_scalar H.local_snd n)

theorem formula (H : BoundedMap T C) (n : ℕ) (x v : Pt) :
    fderiv ℝ (mollify n T) x v =
      ((∫ y, (T y).1 * diff v (kernel n) (x-y)),
        ∫ y, (T y).2 * diff v (kernel n) (x-y)) := by
  have h₁ := ((smooth_scalar H.local_fst n).differentiable (by simp) x).hasFDerivAt
  have h₂ := ((smooth_scalar H.local_snd n).differentiable (by simp) x).hasFDerivAt
  unfold mollify
  rw [(h₁.prodMk h₂).fderiv,ContinuousLinearMap.prod_apply,
    scalar_formula H.local_fst,scalar_formula H.local_snd]
  rfl

theorem derivative_bound (H : BoundedMap T C) (n : ℕ) (x : Pt) :
    ‖fderiv ℝ (mollify n T) x‖ ≤ C * gradientMass n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg H.nonneg
    (integral_nonneg fun _ => norm_nonneg _))
  intro v
  rw [H.formula,Prod.norm_def,max_le_iff]
  exact ⟨(scalar_formula H.local_fst n x v) ▸ scalar_bound H.local_fst H.first n x v,
    (scalar_formula H.local_snd n x v) ▸ scalar_bound H.local_snd H.second n x v⟩

theorem mollify_limit (H : BoundedMap T C) :
    ∀ᵐ x, Tendsto (fun n => mollify n T x) atTop (𝓝 (T x)) := by
  have ht (f : Pt → ℝ) (hf : LocallyIntegrable f volume) :
      ∀ᵐ x, Tendsto (fun n => Push.Chain.avg n f x) atTop (𝓝 (f x)) := by
    simp_rw [avg_eq]
    exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := disc)
      (K := 2) step_zero (Eventually.of_forall (fun n => by
        change Smooth.step n ≤ 2*(Smooth.step n/2)
        linarith)) hf
  filter_upwards [ht _ H.local_fst,ht _ H.local_snd] with x hx hy
  exact hx.prodMk_nhds hy

end BoundedMap

end PlanarLJ.Cap.Calibration
