import CapPushExchange
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

variable {μ : Measure Pt} {v : Pt} {f g A B u w φ : Pt → ℝ}

theorem Bounded.commutator (hf : Bounded f) (hφ : Test φ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x, |avg n (fun y => f y*φ y) x - φ x * avg n f x| ≤ δ := by
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuous_iff.mp
    (hφ.cpt.uniformContinuous_of_continuous hφ.smooth.continuous) δ hd
  filter_upwards [step_zero.eventually (gt_mem_nhds hr)] with n hn x
  have he : (∫ y, δ * kernel n (x-y)) = δ := by
    rw [integral_const_mul,integral_sub_left_eq_self, kernel,(disc n).integral_normed,mul_one]
  rw [avg,avg,mix_eq,mix_eq,← integral_const_mul,
    ← integral_sub (avg_kernel_integrable (int_test hf.integrable hφ) n x)
      ((avg_kernel_integrable hf.integrable n x).const_mul _),← Real.norm_eq_abs]
  apply le_trans _ he.le
  apply norm_integral_le_of_norm_le (((kernel_test n).integrable.comp_sub_left x).const_mul δ)
  filter_upwards [hf.unit] with y hy
  by_cases hz : kernel n (x-y) = 0
  · simp [hz]
  have hk : x-y ∈ Function.support (kernel n) := hz
  rw [kernel,(disc n).support_normed_eq,Metric.mem_ball,dist_zero_right,← dist_eq_norm] at hk
  have hw : |φ y - φ x| ≤ δ := by
    rw [← Real.dist_eq,dist_comm]
    exact (hu (hk.trans hn)).le
  have hp : 0 ≤ kernel n (x-y) := (disc n).nonneg_normed _
  rw [show f y * φ y * kernel n (x-y) - φ x * (f y * kernel n (x-y)) =
    (f y*(φ y-φ x))*kernel n (x-y) by ring,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) hy).trans hw) hp

theorem Bounded.test_limit (hg : Bounded g) (hf : Integrable f) :
    Tendsto (fun n => ∫ x, avg n g x * f x) atTop (𝓝 (∫ x, g x * f x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => |f x|) _ hf.abs
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (avg_bound hg.unit n _)
  · filter_upwards [avg_limit hg.integrable] with x hx
    exact hx.mul_const _
  intro n
  exact (avg_smooth hg.integrable n).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable

theorem square_test (ha : MemLp A 2 μ) (hφ : Test φ) : MemLp (fun x => φ x * A x) 2 μ := by
  obtain ⟨C,hC⟩ := hφ.cpt.exists_bound_of_continuous hφ.smooth.continuous
  apply MemLp.of_le_mul (c := C) ha (hφ.smooth.continuous.aestronglyMeasurable.mul ha.1)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

private theorem avg_error (hf : Bounded f) (hφ : Test φ) (hb : Integrable B μ) :
    Tendsto (fun n => (∫ x, avg n (fun y => f y * φ y) x * B x ∂μ) -
      ∫ x, (φ x * B x) * avg n f x ∂μ) atTop (𝓝 0) := by
  have hu : HasCompactSupport (fun x => f x * φ x) := hφ.cpt.mul_left
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  let t := δ / ((∫ x, |B x| ∂μ) + 1)
  have hp : 0 < t := by unfold t; positivity
  filter_upwards [hf.commutator hφ hp] with n hn
  have hw := avg_test (int_test hf.integrable hφ) hu n
  have hi := hb.bdd_mul hw.smooth.continuous.aestronglyMeasurable
    (hw.cpt.exists_bound_of_continuous hw.smooth.continuous)
  have hj : Integrable (fun x => (φ x * B x) * avg n f x) μ := by
    have ht : Test (fun x => φ x * avg n f x) :=
      ⟨hφ.smooth.mul (avg_smooth hf.integrable n),hφ.cpt.mul_right⟩
    simp_rw [mul_comm (φ _) (B _),mul_assoc]
    exact int_test hb ht
  have he : (∫ x, t * |B x| ∂μ) < δ := by
    rw [integral_const_mul]
    have he' : t * ((∫ x, |B x| ∂μ) + 1) = δ := div_mul_cancel₀ _ (by positivity)
    linarith only [hp,he']
  rw [dist_eq_norm,sub_zero,← integral_sub hi hj]
  apply lt_of_le_of_lt _ he
  apply norm_integral_le_of_norm_le (hb.abs.const_mul _)
  filter_upwards with x
  rw [show avg n (fun y => f y * φ y) x * B x - φ x * B x * avg n f x =
    (avg n (fun y => f y * φ y) x - φ x * avg n f x) * B x by ring,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hn x) (abs_nonneg _)

/-- Symmetric product rule for bounded data with square-integrable
densities relative to a common finite reference measure. The same
averages work for any number of directions and polynomial identities. -/
theorem Carries.product [IsFiniteMeasure μ] (ha : Carries μ v f A) (hb : Carries μ v g B)
    (hf : Bounded f) (hg : Bounded g) (hu : Mean μ f u) (hw : Mean μ g w)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
    Carries μ v (fun x => f x * g x) (fun x => A x * w x + B x * u x) := by
  intro φ hφ
  have h₁ := (hg.test_limit (int_test hf.integrable (hφ.partialD v))).mono_left tail_le
  have h₂ := hw.weak _ (square_test hA hφ)
  have h₃ := ((avg_error hf hφ (hB.integrable (by norm_num))).mono_left tail_le).add
    (hu.weak _ (square_test hB hφ))
  rw [zero_add] at h₃
  have hx := h₂.add h₃
  have he := tendsto_nhds_unique h₁ (hx.congr (fun n => by
    rw [sub_add_cancel,ha.avg_pair hb hf hg hφ n]))
  have he' : (∫ x, f x * g x * diff v φ x) = (∫ x, g x * (f x * diff v φ x)) := by
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [he',he]
  have hi : Integrable (fun x => (φ x * A x) * w x) μ := (square_test hA hφ).integrable_mul hw.square
  have hj : Integrable (fun x => (φ x * B x) * u x) μ := (square_test hB hφ).integrable_mul hu.square
  rw [← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards with x
  ring

end Chain
end PlanarLJ.Cap.Push
