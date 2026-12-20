import CapPushKernel
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

open Metric

/-- Compact cutoffs obtained from the same symmetric mollifier as the
product formula. No smoothness of a distance function is required. -/
private def pad (K : Set Pt) (n : ℕ) :=
  (thickening (Smooth.step n) K).indicator (fun _ => (1:ℝ))

variable {K : Set Pt}

private theorem pad_test (hk : IsCompact K) (n : ℕ) : Test (avg n (pad K n)) := by
  have hc := hk.cthickening (r := Smooth.step n)
  have hi : Integrable (pad K n) :=
    (integrableOn_const (measure_mono (thickening_subset_cthickening _ _) |>.trans_lt
      hc.measure_lt_top).ne).integrable_indicator isOpen_thickening.measurableSet
  apply avg_test hi
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra h
  exact hx (Set.indicator_of_notMem (fun h' => h (thickening_subset_cthickening _ _ h')) _)

private theorem pad_bound (K : Set Pt) (n : ℕ) (x : Pt) : |avg n (pad K n) x| ≤ 1 := by
  apply avg_bound
  filter_upwards with y
  simp only [pad,Set.indicator]
  split <;> norm_num

private theorem pad_limit (hk : IsCompact K) (x : Pt) :
    ∀ᶠ n in atTop, avg n (pad K n) x = K.indicator (fun _ => (1:ℝ)) x := by
  by_cases hx : x ∈ K
  · filter_upwards with n
    have he (y : Pt) (hy : y ∈ ball x (Smooth.step n)) : pad K n y = 1 :=
      Set.indicator_of_mem (mem_thickening_iff.mpr ⟨x,hx,mem_ball.mp hy⟩) _
    have hx' := he _ (mem_ball_self (step_pos _))
    rw [avg_constant (fun y hy => (he y hy).trans hx'.symm),hx',Set.indicator_of_mem hx]
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hk.isClosed.isOpen_compl.mem_nhds hx)
  filter_upwards [step_zero.eventually (gt_mem_nhds (half_pos hr))] with n hn
  have he (y : Pt) (hy : y ∈ ball x (Smooth.step n)) : pad K n y = 0 := by
    apply Set.indicator_of_notMem
    intro hy'
    obtain ⟨z,hz,hzy⟩ := mem_thickening_iff.mp hy'
    exact h (mem_ball.mpr ((dist_triangle z y x).trans_lt
      (by rw [dist_comm z y]; linarith only [mem_ball.mp hy,hn,hzy]))) hz
  have hx' := he _ (mem_ball_self (step_pos _))
  rw [avg_constant (fun y hy => (he y hy).trans hx'.symm),hx',Set.indicator_of_notMem hx]

variable {μ : Measure Pt} {u v : Pt → ℝ}

theorem zero_of_tests (hu : Integrable u μ)
    (he : ∀ φ : Pt → ℝ, Test φ → (∫ x, φ x * u x ∂μ) = 0) : u =ᵐ[μ] 0 := by
  apply ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero hu
  intro S hs
  let F (n : ℕ) (x : Pt) := avg n (pad S n) x * u x
  have ht : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, S.indicator u x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |u x|) _ hu.abs
    · intro n
      filter_upwards with x
      dsimp only [F]
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (pad_bound _ _ _)
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [pad_limit hs x] with n hn
      dsimp only [F]
      rw [hn]
      by_cases hx : x ∈ S <;> simp [hx]
    intro n
    exact (pad_test hs n).smooth.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable
  rw [integral_indicator hs.measurableSet] at ht
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => (he _ (pad_test hs n)).symm)

theorem eq_of_tests (hu : Integrable u μ) (hv : Integrable v μ)
    (he : ∀ φ : Pt → ℝ, Test φ → (∫ x, φ x * u x ∂μ) = ∫ x, φ x * v x ∂μ) :
    u =ᵐ[μ] v := by
  have h : u - v =ᵐ[μ] 0 := by
    apply zero_of_tests (hu.sub hv)
    intro φ hφ
    have hc := hφ.smooth.continuous
    have hb := hφ.cpt.exists_bound_of_continuous hc
    simp only [Pi.sub_apply,mul_sub]
    rw [integral_sub (hu.bdd_mul hc.aestronglyMeasurable hb)
      (hv.bdd_mul hc.aestronglyMeasurable hb),he φ hφ,sub_self]
  filter_upwards [h] with x hx
  exact sub_eq_zero.mp hx

end Chain
end PlanarLJ.Cap.Push
