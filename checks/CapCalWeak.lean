import CapCalConvolution
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

variable {T : Pt → Pt} {g : Pt → ℝ} {C : ℝ}

def kernelAt (n : ℕ) (x y : Pt) := kernel n (x-y)

theorem kernelAt_test (n : ℕ) (x : Pt) : Test (kernelAt n x) :=
  ⟨(kernel_test n).smooth.comp (contDiff_const.sub contDiff_id),
    (kernel_test n).cpt.comp_homeomorph (Homeomorph.subLeft _)⟩

theorem kernelAt_nonneg (n : ℕ) (x y : Pt) : 0 ≤ kernelAt n x y :=
  (disc n).nonneg_normed _

theorem kernelAt_integral (n : ℕ) (x : Pt) : (∫ y, kernelAt n x y) = 1 :=
  (integral_sub_left_eq_self (kernel n) volume x).trans (disc n).integral_normed

theorem kernelAt_diff (n : ℕ) (v x y : Pt) :
    diff v (kernelAt n x) y = -diff v (kernel n) (x-y) := by
  have h := ((kernel_test n).differentiable (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
  unfold diff kernelAt
  erw [h.fderiv]
  simp

/-- Distributional test identity, with exactly the sign convention
used by the triangular transport. -/
theorem BoundedMap.divergence_eq (h : BoundedMap T C) (n : ℕ) (x : Pt) :
    divergence (mollify n T) x =
      -(∫ y, diff e₁ (kernelAt n x) y * (T y).1 + diff e₂ (kernelAt n x) y * (T y).2) := by
  have hi := kernel_int h.local_fst ((kernel_test n).partialD e₁) x
  have hj := kernel_int h.local_snd ((kernel_test n).partialD e₂) x
  rw [divergence,h.formula,h.formula]
  simp only
  erw [← integral_add hi hj,← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  rw [kernelAt_diff,kernelAt_diff]
  simp only [Function.comp_apply]
  ring

theorem Weak.average (hw : Weak T g) (h : BoundedMap T C) (n : ℕ) (x : Pt) :
    Push.Chain.avg n g x ≤ divergence (mollify n T) x := by
  rw [h.divergence_eq,Push.Chain.avg,mix_eq]
  apply le_trans _ (hw _ (kernelAt_test n x) (kernelAt_nonneg n x))
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with y
  exact mul_comm _ _

/-- Symmetric averaging transfers the smoothing from the possibly
unbounded source to the bounded test weight. -/
theorem average_exchange {f : Pt → ℝ} (hf : Integrable f) (hg : Integrable g) (n : ℕ) :
    (∫ x, f x * Push.Chain.avg n g x) = ∫ x, Push.Chain.avg n f x * g x := by
  let H := fun x y : Pt => f x * (g y * kernel n (x-y))
  have hi : Integrable (Function.uncurry H) (volume.prod volume) := by
    have hm := (kernel_test n).smooth.continuous
    obtain ⟨K,hk⟩ := (kernel_test n).cpt.exists_bound_of_continuous hm
    have hc : Continuous (fun z : Pt × Pt => kernel n (z.1-z.2)) :=
      hm.comp (continuous_fst.sub continuous_snd)
    apply ((hf.mul_prod hg).bdd_mul hc.aestronglyMeasurable ⟨K,fun z => hk _⟩).congr
    filter_upwards with z
    simp only [Function.uncurry,H]
    ring
  simp only [Push.Chain.avg,mix_eq,← integral_const_mul,← integral_mul_const]
  rw [integral_integral_swap (f := H) hi]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  have he : kernel n (x-y) = kernel n (y-x) := by rw [← kernel_even n (x-y),neg_sub]
  unfold H
  rw [he]
  ring

theorem average_test_limit {f : Pt → ℝ} (hf : Bounded f) (hg : Integrable g) :
    Tendsto (fun n => ∫ x, f x * Push.Chain.avg n g x) atTop (𝓝 (∫ x, f x*g x)) :=
  (hf.test_limit hg).congr fun n => (average_exchange hf.integrable hg n).symm

end PlanarLJ.Cap.Calibration
