import CapPushCurl
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

def disc (n : ℕ) : ContDiffBump (0 : Pt) :=
  ⟨Smooth.step n/2,Smooth.step n,half_pos (step_pos n),half_lt_self (step_pos n)⟩

def kernel (n : ℕ) := (disc n).normed volume

def avg (n : ℕ) (f : Pt → ℝ) := mix f (kernel n)

theorem kernel_test (n : ℕ) : Test (kernel n) :=
  ⟨(disc n).contDiff_normed,(disc n).hasCompactSupport_normed⟩

theorem kernel_even (n : ℕ) (x : Pt) : kernel n (-x) = kernel n x :=
  (disc n).normed_neg _

theorem kernel_odd (n : ℕ) (v x : Pt) :
    diff v (kernel n) (-x) = -diff v (kernel n) x := by
  have h := ((kernel_test n).differentiable (-x)).hasFDerivAt.comp x
    (hasFDerivAt_id (𝕜 := ℝ) x).neg
  have he : kernel n ∘ Neg.neg = kernel n := funext (kernel_even n)
  rw [he] at h
  rw [diff,diff,h.fderiv]
  simp

variable {f g : Pt → ℝ} {n : ℕ}

theorem avg_smooth (hf : Integrable f) (n : ℕ) : ContDiff ℝ ∞ (avg n f) :=
  (kernel_test n).cpt.contDiff_convolution_right mult hf.locallyIntegrable (kernel_test n).smooth

theorem avg_test (hf : Integrable f) (hk : HasCompactSupport f) (n : ℕ) :
    Test (avg n f) :=
  ⟨avg_smooth hf n,hk.convolution mult (kernel_test n).cpt⟩

theorem avg_diff (hf : Integrable f) (n : ℕ) (v : Pt) :
    diff v (avg n f) = mix f (diff v (kernel n)) := by
  ext x
  have h := kernel_test n
  have h₁ := h.cpt.hasFDerivAt_convolution_right mult hf.locallyIntegrable
    (h.smooth.of_le (by simp)) x
  unfold diff avg mix
  rw [h₁.fderiv,convolution_precompR_apply mult hf.locallyIntegrable
    (h.cpt.fderiv ℝ) (h.smooth.continuous_fderiv (by simp))]

theorem avg_eq (n : ℕ) (f : Pt → ℝ) (x : Pt) :
    avg n f x = ((disc n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x := by
  rw [avg,mix_eq,convolution_eq_swap]
  apply integral_congr_ae
  filter_upwards with t
  exact mul_comm _ _

theorem avg_limit (hf : Integrable f) :
    ∀ᵐ x, Tendsto (fun n => avg n f x) atTop (𝓝 (f x)) := by
  simp_rw [avg_eq]
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := disc)
    (K := 2) step_zero (Eventually.of_forall (fun n => by
      change Smooth.step n ≤ 2*(Smooth.step n/2)
      linarith)) hf.locallyIntegrable

theorem avg_constant {x : Pt} (h : ∀ y ∈ Metric.ball x (Smooth.step n), f y = f x) : avg n f x = f x := by
  rw [avg_eq]
  exact ContDiffBump.normed_convolution_eq_right h

theorem avg_bound (hf : ∀ᵐ x, |f x| ≤ 1) (n : ℕ) (x : Pt) : |avg n f x| ≤ 1 := by
  rw [← Real.norm_eq_abs,avg,mix_eq]
  have he : (∫ y, kernel n (x-y)) = 1 :=
    (integral_sub_left_eq_self _ volume x).trans (disc n).integral_normed
  apply le_trans _ he.le
  apply norm_integral_le_of_norm_le ((kernel_test n).integrable.comp_sub_left x)
  filter_upwards [hf] with y hy
  have hn : 0 ≤ kernel n (x-y) := (disc n).nonneg_normed _
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
  exact mul_le_of_le_one_left hn hy

theorem avg_kernel_integrable (hf : Integrable f) (n : ℕ) (x : Pt) :
    Integrable (fun t => f t * kernel n (x-t)) :=
  (kernel_test n).cpt.convolutionExists_right mult hf.locallyIntegrable
    (kernel_test n).smooth.continuous x
end Chain
end PlanarLJ.Cap.Push
