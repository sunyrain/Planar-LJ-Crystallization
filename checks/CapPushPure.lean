import CapPushSurface
import CapWindowArea
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

open Metric
open Classical
variable {μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {χ : Pt → ℝ} {p : Pt} {d : ℝ}

private theorem kernel_le (j : ℕ) (x : Pt) : kernel j x ≤ 1 / (Smooth.step j)^2 := by
  have hr : Module.finrank ℝ Pt = 2 := by simp [Pt,Module.finrank_prod]
  have he := (disc j).normed_le_div_measure_closedBall_rOut (μ := volume) 2
    (by change Smooth.step j ≤ 2*(Smooth.step j/2); linarith) x
  rw [hr,show (disc j).rOut = Smooth.step j from rfl,Window.square_area _ (step_pos j).le] at he
  exact he.trans_eq (by ring)

private theorem kernel_osc (hf : Integrable χ) (p : Pt) (d : ℝ) (j : ℕ) :
    |avg j χ p - d| ≤ 1 / (Smooth.step j)^2 *
      ∫ x in closedBall p (Smooth.step j), |χ x - d| := by
  let S := closedBall p (Smooth.step j)
  have hs : MeasurableSet S := measurableSet_closedBall
  have hi : Integrable (S.indicator (fun x => |χ x-d|)) :=
    (integrable_indicator_iff hs).mpr
      ((hf.integrableOn.sub (integrableOn_const (isCompact_closedBall p
        (Smooth.step j)).measure_lt_top.ne)).abs)
  have he : (∫ x, d * kernel j (p-x)) = d := by
    rw [integral_const_mul,integral_sub_left_eq_self,kernel,(disc j).integral_normed,mul_one]
  rw [← Real.norm_eq_abs,avg,mix_eq]
  conv_lhs => rw [← he]
  rw [← integral_sub (avg_kernel_integrable hf j p)
    (((kernel_test j).integrable.comp_sub_left p).const_mul d),
    ← integral_indicator hs,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards with x
  have hk : 0 ≤ kernel j (p-x) := (disc j).nonneg_normed _
  rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hk]
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx,mul_comm]
    exact mul_le_mul_of_nonneg_right (kernel_le _ _) (abs_nonneg _)
  have hz : kernel j (p-x) = 0 := by
    by_contra hn
    change p-x ∈ Function.support (kernel j) at hn
    rw [kernel,(disc j).support_normed_eq,mem_ball,dist_zero_right,← dist_eq_norm] at hn
    exact hx (mem_closedBall'.mpr hn.le)
  rw [hz,Set.indicator_of_notMem hx,mul_zero,mul_zero]

theorem Pure.avg_tendsto (h : Pure χ p d) (hi : Integrable χ) :
    Tendsto (fun j => avg j χ p) atTop (𝓝 d) := by
  have ht : Tendsto Smooth.step atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨step_zero,Eventually.of_forall step_pos⟩
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [ht.eventually (h _ (half_pos hd))] with j hj
  rw [Real.dist_eq]
  have hp := step_pos j
  apply (kernel_osc hi _ _ _).trans_lt
  exact (mul_le_mul_of_nonneg_left hj (by positivity)).trans_lt
    ((show 1/(Smooth.step j)^2 * (δ/2*(Smooth.step j)^2) = δ/2 by field_simp).trans_lt
      (half_lt_self hd))

/-- A pure-phase blowup would force the classical mollified value to be
equal to that phase. Test weak convergence on its measurable level set. -/
theorem Interface.no_pure [IsFiniteMeasure μ] (I : Interface G) (hi : Bounded (solid z))
    (hd : d ≠ 1/2) : ∀ᵐ p ∂I.perimeter, ¬Pure (solid z) p d := by
  let S := I.rim ∩ {x | Tendsto (fun j => avg j (solid z) x) atTop (𝓝 d)}
  have hs : MeasurableSet S := I.rim_meas.inter
    (measurableSet_tendsto (𝓝 d) (fun j => (avg_smooth hi.integrable j).continuous.measurable))
  have hl : Tendsto (fun j => ∫ x in S, avg j (solid z) x ∂μ) atTop
      (𝓝 (∫ _ in S, d ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1) _ (integrable_const _)
    · intro j
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact avg_bound hi.unit j x
    · filter_upwards [ae_restrict_mem hs] with x hx
      exact hx.2
    intro j
    exact (avg_smooth hi.integrable j).continuous.aestronglyMeasurable
  have he (f : Pt → ℝ) : (∫ x, S.indicator (fun _ => (1:ℝ)) x * f x ∂μ) =
      ∫ x in S, f x ∂μ := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ S <;> simp [hx]
  have hw := I.mean.weak _ ((memLp_const (1:ℝ)).indicator hs)
  simp_rw [he] at hw
  have hh : (∫ x in S, I.average x ∂μ) = ∫ _ in S, (1:ℝ)/2 ∂μ :=
    setIntegral_congr_fun hs (fun _ hx => hx.1)
  rw [hh,setIntegral_const,smul_eq_mul] at hw
  rw [setIntegral_const,smul_eq_mul] at hl
  have hzero : μ.real S = 0 := by
    by_contra hn
    exact hd (mul_left_cancel₀ hn (tendsto_nhds_unique (hl.mono_left tail_le) hw))
  have hn : ∀ᵐ x ∂μ, x ∉ S := by
    apply ae_iff.mpr
    simpa only [not_not] using
      ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right (measure_ne_top μ S)
  filter_upwards [I.ae_rim,I.ae hn] with x hx hm hp
  exact hm ⟨hx,hp.avg_tendsto hi.integrable⟩
end Chain
end PlanarLJ.Cap.Push
