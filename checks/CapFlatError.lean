import CapFlatTest
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Push.Chain

open Smooth Classical
variable {μ : Measure Pt} {f g : Pt → ℝ} {x v : Pt} {K C : ℝ}

open scoped ContDiff
open Metric
variable {φ : Pt → ℝ} {r : ℝ}

/-- A normalized compact cutoff with an honest plateau. -/
def cutoff : ContDiffBump (0:Pt) := ⟨1,2,by norm_num,by norm_num⟩

theorem cutoff_test : Test cutoff := ⟨cutoff.contDiff,cutoff.hasCompactSupport⟩

theorem carrier_bound [IsFiniteMeasure μ] (A : Entry μ v f)
    (hf : ∀ᵐ u, |f u| ≤ 1) (hφ : Test φ) :
    |∫ u, φ u*A.d u ∂μ| ≤ ∫ u, |diff v φ u| := by
  rw [← A.action φ hφ]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (hφ.partialD v).integrable.abs
  filter_upwards [hf] with u hu
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hu

theorem local_error [IsFiniteMeasure μ] (hg : Integrable g μ) (hφ : Test φ)
    (h₀ : ∀ u, |φ u| ≤ 1) (hh : ∀ u ∉ closedBall x r, φ u = 0) :
    |(∫ u, φ u*g u ∂μ)-(∫ u, φ u*g x ∂μ)| ≤
      ∫ u in closedBall x r, |g u-g x| ∂μ := by
  have hi (k : Pt → ℝ) (hk : Integrable k μ) : Integrable (fun u => φ u*k u) μ :=
    hk.bdd_mul hφ.smooth.continuous.aestronglyMeasurable ⟨1,fun u => h₀ u⟩
  rw [← integral_sub (hi g hg) (hi (fun _ => g x) (integrable_const _)),
    ← integral_indicator measurableSet_closedBall]
  apply abs_integral_le_integral_abs.trans
  have hI := (hg.sub (integrable_const (g x))).abs.indicator (measurableSet_closedBall
    (x := x) (ε := r))
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hI
  filter_upwards with u
  by_cases hu : u ∈ closedBall x r
  · rw [Set.indicator_of_mem hu,← mul_sub,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (h₀ _)
  rw [Set.indicator_of_notMem hu,hh u hu]
  simp

theorem cutoff_full (x : Pt) (_hr : 0 < r) (u : Pt) :
    rescale x r cutoff u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨cutoff.nonneg,cutoff.le_one⟩

theorem cutoff_support (x : Pt) (hr : 0 < r) (u : Pt) (hu : u ∉ closedBall x (2*r)) :
    rescale x r cutoff u = 0 := by
  apply cutoff.zero_of_le_dist
  rw [dist_zero_right,rescale_norm x u hr]
  exact (le_div_iff₀ hr).mpr (not_le.mp (mt Metric.mem_closedBall.mpr hu)).le

theorem cutoff_dominates [IsFiniteMeasure μ] (x : Pt) (hr : 0 < r) :
    μ.real (closedBall x r) ≤ ∫ u, rescale x r cutoff u ∂μ := by
  have hi := rescale_test cutoff_test x hr
  have h₁ : Integrable (rescale x r cutoff) μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' hi.smooth.continuous.aestronglyMeasurable
    filter_upwards with u
    rw [Real.norm_of_nonneg (cutoff_full x hr u).1]
    exact (cutoff_full x hr u).2
  have he : μ.real (closedBall x r) = ∫ u, (closedBall x r).indicator (fun _ => (1:ℝ)) u ∂μ :=
    (integral_indicator_one measurableSet_closedBall).symm
  rw [he]
  apply integral_mono ((integrable_const _).indicator measurableSet_closedBall) h₁
  intro u
  by_cases hu : u ∈ closedBall x r
  · rw [Set.indicator_of_mem hu]
    apply le_of_eq
    symm
    apply cutoff.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,rescale_norm x u hr]
    exact (div_le_one hr).mpr (Metric.mem_closedBall.mp hu)
  rw [Set.indicator_of_notMem hu]
  exact (cutoff_full x hr u).1

end Push.Chain

end PlanarLJ.Cap
