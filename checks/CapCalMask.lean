import CapCalBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

variable {K E : Set Pt} {μ : Measure Pt}

private def pad (K : Set Pt) (n : ℕ) :=
  (thickening (2 * Smooth.step n) K).indicator (fun _ => (1:ℝ))

def mask (K : Set Pt) (n : ℕ) := avg n (pad K n)

theorem mask_test (hk : IsCompact K) (n : ℕ) : Test (mask K n) := by
  have hc := hk.cthickening (r := 2 * Smooth.step n)
  have hi : Integrable (pad K n) :=
    (integrableOn_const (measure_mono (thickening_subset_cthickening _ _) |>.trans_lt
      hc.measure_lt_top).ne).integrable_indicator isOpen_thickening.measurableSet
  apply avg_test hi
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra h
  exact hx (Set.indicator_of_notMem (fun h' => h (thickening_subset_cthickening _ _ h')) _)

theorem mask_range (K : Set Pt) (n : ℕ) (x : Pt) : mask K n x ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rw [mask,Push.Chain.avg,mix_eq]
    exact integral_nonneg fun y => mul_nonneg (Set.indicator_nonneg
      (fun _ _ => zero_le_one) _) ((disc n).nonneg_normed _)
  apply (le_abs_self _).trans
  apply avg_bound
  filter_upwards with y
  simp only [pad,Set.indicator]
  split <;> norm_num

theorem mask_one {x : Pt} (hx : x ∈ K) (n : ℕ) :
    mask K n =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [Metric.ball_mem_nhds x (step_pos n)] with y hy
  have he (z : Pt) (hz : z ∈ ball y (Smooth.step n)) : pad K n z = 1 := by
    apply Set.indicator_of_mem
    apply mem_thickening_iff.mpr
    exact ⟨x,hx,(dist_triangle z y x).trans_lt (by linarith only [mem_ball.mp hz,mem_ball.mp hy])⟩
  have hy' := he y (mem_ball_self (step_pos n))
  exact (avg_constant (fun z hz => (he z hz).trans hy'.symm)).trans hy'

theorem mask_limit (hk : IsCompact K) (x : Pt) :
    ∀ᶠ n in atTop, mask K n x = K.indicator (fun _ => (1:ℝ)) x := by
  by_cases hx : x ∈ K
  · exact Eventually.of_forall fun n => (mask_one hx n).eq_of_nhds.trans
      (Set.indicator_of_mem hx (fun _ => (1:ℝ))).symm
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hk.isClosed.isOpen_compl.mem_nhds hx)
  filter_upwards [step_zero.eventually (gt_mem_nhds (by positivity : 0 < r/3))] with n hn
  have he (y : Pt) (hy : y ∈ ball x (Smooth.step n)) : pad K n y = 0 := by
    apply Set.indicator_of_notMem
    intro hy'
    obtain ⟨z,hz,hzy⟩ := mem_thickening_iff.mp hy'
    exact h (mem_ball.mpr ((dist_triangle z y x).trans_lt
      (by rw [dist_comm z y]; linarith only [mem_ball.mp hy,hn,hzy]))) hz
  have hx' := he _ (mem_ball_self (step_pos _))
  rw [mask,avg_constant (fun y hy => (he y hy).trans hx'.symm),hx',Set.indicator_of_notMem hx]

/-- Compact approximations from inside, eventually correct almost
everywhere for an arbitrary finite reference measure. -/
theorem compact_sequence [IsFiniteMeasure μ] (he : MeasurableSet E) :
    ∃ K : ℕ → Set Pt, (∀ n, IsCompact (K n)) ∧
      ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ K n ↔ x ∈ E := by
  choose J hj hk hm using fun n =>
    he.exists_isCompact_diff_lt (measure_ne_top μ E) (ENNReal.ofReal_pos.mpr (step_pos n)).ne'
  let K := fun n => ⋃ i ∈ Finset.range n, J i
  have hn : μ (E \ ⋃ n, J n) = 0 := by
    have ht := ENNReal.tendsto_ofReal step_zero
    rw [ENNReal.ofReal_zero] at ht
    apply nonpos_iff_eq_zero.mp
    apply ge_of_tendsto' ht
    intro n
    exact (measure_mono (Set.diff_subset_diff_right (Set.subset_iUnion J n))).trans (hm n).le
  refine ⟨K,fun n => (Finset.range n).isCompact_biUnion (fun i _ => hk i),?_⟩
  have hu : ∀ᵐ x ∂μ, x ∉ E \ ⋃ n, J n := by simpa only [ae_iff,not_not] using hn
  filter_upwards [hu] with x hx
  by_cases h : x ∈ E
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (of_not_not fun h' => hx ⟨h,h'⟩)
    filter_upwards [eventually_gt_atTop i] with n hn
    exact iff_of_true (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hn,hi⟩) h
  filter_upwards with n
  apply iff_of_false _ h
  intro hh
  obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hh
  exact h (hj i hi)

end PlanarLJ.Cap.Calibration
