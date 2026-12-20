import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import CapFlat
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Push.Chain

open Smooth Classical
variable {μ : Measure Pt} {f g : Pt → ℝ} {x v : Pt} {K C : ℝ}

/-- Differentiation for the reference measure, which need not have
any a priori comparison with planar Lebesgue measure. -/
theorem differentiates_ae [IsFiniteMeasure μ] (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Differentiates μ f x := by
  let V := Besicovitch.vitaliFamily μ
  filter_upwards [V.ae_tendsto_average_norm_sub hf.locallyIntegrable,
    V.ae_eventually_measure_pos] with x hx hp
  intro δ hδ
  have ht := Besicovitch.tendsto_filterAt μ x
  filter_upwards [ht.eventually hp,(hx.comp ht).eventually_lt_const hδ] with r hr hav
  have hpos : 0 < μ.real (Metric.closedBall x r) :=
    ENNReal.toReal_pos hr.ne' (measure_ne_top _ _)
  simp only [Function.comp_apply,setAverage_eq,Real.norm_eq_abs,smul_eq_mul,
    ← div_eq_inv_mul] at hav
  exact ((div_lt_iff₀ hpos).mp hav).le

/-- A fixed contraction across doubled balls removes the relative
error term. The initial scale may depend on the point. -/
theorem growth_of_doubling [IsFiniteMeasure μ] (hC : 0 ≤ C)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), μ.real (Metric.closedBall x r) ≤
      C*r + μ.real (Metric.closedBall x (2*r))/4) : LinearGrowth μ x := by
  obtain ⟨b,hb,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  change 0 < b at hb
  let K := 2*C + μ.real Set.univ/b + 1
  have hK : 0 < K := by unfold K; positivity
  have hk : 2*C ≤ K := by
    unfold K
    linarith only [div_nonneg (show 0 ≤ μ.real Set.univ from measureReal_nonneg) hb.le]
  have hu : μ.real Set.univ ≤ K*b := by
    apply (div_le_iff₀ hb).mp
    unfold K
    linarith only [hC]
  have hi (n : ℕ) : ∀ r : ℝ, 0 < r → b ≤ 2^n*r →
      μ.real (Metric.closedBall x r) ≤ K*r := by
    induction n with
    | zero =>
      intro r hr hh
      rw [pow_zero,one_mul] at hh
      exact (measureReal_mono (Set.subset_univ _)).trans
        (hu.trans (mul_le_mul_of_nonneg_left hh hK.le))
    | succ n ih =>
      intro r hr hh
      by_cases hbr : b ≤ r
      · exact (measureReal_mono (Set.subset_univ _)).trans
          (hu.trans (mul_le_mul_of_nonneg_left hbr hK.le))
      rw [pow_succ,mul_assoc] at hh
      apply (show μ.real (Metric.closedBall x r) ≤ C*r + μ.real (Metric.closedBall x (2*r))/4
        from hs ⟨hr,le_of_not_ge hbr⟩).trans
      linarith only [ih (2*r) (by positivity) hh,mul_le_mul_of_nonneg_right hk hr.le]
  refine ⟨K,hK,fun r hr => ?_⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (b/r) (show (1:ℝ) < 2 by norm_num)
  exact hi n r hr ((div_lt_iff₀ hr).mp hn).le

end Push.Chain

end PlanarLJ.Cap
