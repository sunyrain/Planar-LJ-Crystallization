import CapWeak
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open scoped ContDiff Convolution

namespace Smooth

variable {K : Set Pt} {z : Pt → ℝ} {Z : ℕ → Pt → ℝ} {i : ℕ}

theorem Sample.total (h : Sample K z) : (∫ x, |z x|) ≤ volume.real K := by
  have hi : Integrable (K.indicator fun _ => (1:ℝ)) :=
    (integrableOn_const h.compact.measure_lt_top.ne).integrable_indicator h.compact.measurableSet
  have he : (∫ x, K.indicator (fun _ => (1:ℝ)) x) = volume.real K := by
    rw [integral_indicator_const _ h.compact.measurableSet,smul_eq_mul,mul_one]
  rw [← he]
  refine integral_mono h.integrable.abs hi (fun x => ?_)
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
    exact h.bound x
  have hz : z x = 0 := of_not_not fun hn => hx (h.inside hn)
  simp [hz,hx]

theorem low_equicontinuous (K : Set Pt) (i : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z, Sample K z → ∀ x y, dist x y < δ →
      dist (low i z x) (low i z y) < ε := by
  let c := ε/(volume.real K + 1)
  have hc : 0 < c := div_pos he (by positivity)
  have htest := bump_test (step_pos i)
  obtain ⟨δ,hd,hh⟩ := Metric.uniformContinuous_iff.mp
    (htest.cpt.uniformContinuous_of_continuous htest.smooth.continuous) c hc
  refine ⟨δ,hd,fun f hf x y hxy => ?_⟩
  rw [Real.dist_eq,← Real.norm_eq_abs,low,mix_eq,mix_eq,← integral_sub
    (hf.mix_integrable htest x) (hf.mix_integrable htest y)]
  have h₁ : (∫ t, |f t| * c) < ε := by
    rw [integral_mul_const]
    have heq : (volume.real K + 1) * c = ε := mul_div_cancel₀ _ (by positivity)
    exact (mul_lt_mul_of_pos_right (by linarith only [hf.total] :
      (∫ t, |f t|) < volume.real K + 1) hc).trans_eq heq
  apply lt_of_le_of_lt _ h₁
  apply norm_integral_le_of_norm_le (hf.integrable.abs.mul_const c)
  filter_upwards with t
  rw [← mul_sub,Real.norm_eq_abs,abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Real.dist_eq]
  exact (hh (by rw [dist_sub_right]; exact hxy)).le

/-- A single extraction works for every smoothing radius. Countably
many scalar samples suffice, with no choice of mollifier depending on Z. -/
theorem extract_low (h : ∀ n, Sample K (Z n)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∀ i x, _root_.CauchySeq (fun n => low i (Z (u n)) x) := by
  let p := TopologicalSpace.denseSeq Pt
  let D := Set.Icc (-mass) mass
  let A (n : ℕ) (w : ℕ × ℕ) : D :=
    ⟨low w.1 (Z n) (p w.2),abs_le.mp ((h n).mix_mass (step_pos w.1) _)⟩
  letI : CompactSpace D := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨a,_,u,hu,ht⟩ := isCompact_univ.tendsto_subseq (x := A) (fun _ => Set.mem_univ _)
  refine ⟨u,hu,fun i x => Metric.cauchySeq_iff.mpr ?_⟩
  intro ε he
  have he' : 0 < ε/3 := by positivity
  obtain ⟨δ,hd,hδ⟩ := low_equicontinuous K i he'
  obtain ⟨j,hx⟩ := (TopologicalSpace.denseRange_denseSeq Pt).exists_dist_lt x hd
  have ht' := (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp ht (i,j))
  have hseq : _root_.CauchySeq (fun n => low i (Z (u n)) (p j)) := ht'.cauchySeq
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hseq _ he'
  refine ⟨N,fun m hm n hn => ?_⟩
  have h₁ := hδ _ (h (u m)) x (p j) hx
  have h₂ := hδ _ (h (u n)) x (p j) hx
  have h₃ := hN m hm n hn
  apply lt_of_le_of_lt (dist_triangle4 _ (low i (Z (u m)) (p j))
    (low i (Z (u n)) (p j)) _)
  rw [dist_comm _ (low i (Z (u n)) x)]
  linarith only [h₁,h₂,h₃]

def separation (f g : Pt → ℝ) := ∫ x, |f x - g x|

theorem low_limit (h : ∀ n, Sample K (Z n))
    (hc : ∀ x, _root_.CauchySeq (fun n => low i (Z n) x)) :
    Tendsto (fun p : ℕ × ℕ => separation (low i (Z p.1)) (low i (Z p.2))) atTop (𝓝 0) := by
  let A := halo K
  have hA : IsCompact A := (h 0).compact.add (isCompact_closedBall _ _)
  have hi : Integrable (A.indicator fun _ => 2*mass) :=
    (integrableOn_const hA.measure_lt_top.ne).integrable_indicator hA.measurableSet
  have hseq : ∀ᵐ x, Tendsto (fun p : ℕ × ℕ =>
      |low i (Z p.1) x - low i (Z p.2) x|) atTop (𝓝 (0:ℝ)) := by
    filter_upwards with x
    simpa only [Real.dist_eq] using cauchySeq_iff_tendsto_dist_atTop_0.mp (hc x)
  have te := tendsto_integral_filter_of_dominated_convergence
    (f := fun _ => (0:ℝ)) (A.indicator fun _ => 2*mass)
    (F := fun p : ℕ × ℕ => fun x => |low i (Z p.1) x - low i (Z p.2) x|)
    (Eventually.of_forall fun p => (((h p.1).low_test i).integrable.sub
      ((h p.2).low_test i).integrable).abs.aestronglyMeasurable) (by
      filter_upwards with p
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_abs]
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx]
        apply (abs_sub _ _).trans
        unfold low
        linarith only [(h p.1).mix_mass (step_pos i) x,(h p.2).mix_mass (step_pos i) x]
      have hz (n) : low i (Z n) x = 0 := of_not_not fun hn => hx ((h n).halo i hn)
      simp [hx,hz]) hi hseq
  simpa only [separation,integral_zero] using te

end Smooth

end PlanarLJ.Cap
