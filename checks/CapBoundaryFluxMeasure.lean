import CapCalMask
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count

open Smooth Push Metric
open scoped ContDiff
open Classical

open Calibration

variable {P Q : Measure Pt} [IsFiniteMeasure P] [IsFiniteMeasure Q] {c : ℝ}

theorem mask_mass {K : Set Pt} (hk : IsCompact K) :
    Tendsto (fun n => ∫ x, mask K n x ∂P) atTop (𝓝 (P.real K)) := by
  have he : P.real K = ∫ x, K.indicator (fun _ => (1:ℝ)) x ∂P := by
    rw [integral_indicator_const _ hk.measurableSet,smul_eq_mul,mul_one]
  rw [he]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1) _ (integrable_const _)
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (mask_range K n x).1]
    exact (mask_range K n x).2
  · exact Eventually.of_forall fun x => tendsto_const_nhds.congr' ((mask_limit hk x).mono
      fun _ h => h.symm)
  intro n
  exact (mask_test hk n).smooth.continuous.aestronglyMeasurable

/-- Test inequalities with smooth nonnegative functions suffice,
including for two mutually singular finite Borel measures. -/
theorem measure_le_of_tests (hc : 0 ≤ c)
    (ht : ∀ f : Pt → ℝ, Test f → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂P) ≤ c * ∫ x, f x ∂Q) :
    P ≤ ENNReal.ofReal c • Q := by
  have hk (K : Set Pt) (hK : IsCompact K) : P K ≤ (ENNReal.ofReal c • Q) K := by
    have hh := le_of_tendsto_of_tendsto' (mask_mass (P := P) hK)
      ((mask_mass (P := Q) hK).const_mul c)
      (fun n => ht _ (mask_test hK n) (fun x => (mask_range K n x).1))
    have he := ENNReal.ofReal_le_ofReal hh
    rw [ENNReal.ofReal_mul hc,Measure.real,Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
    simpa only [Measure.smul_apply,smul_eq_mul] using he
  apply Measure.le_iff.mpr
  intro A hA
  rw [hA.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top P A)]
  exact iSup_le fun K => iSup_le fun h => iSup_le fun hK => (hk K hK).trans (measure_mono h)

omit [IsFiniteMeasure P] in
theorem real_le_of_measure (hc : 0 ≤ c) (h : P ≤ ENNReal.ofReal c • Q) (A : Set Pt) :
    P.real A ≤ c * Q.real A := by
  have hh := h A
  rw [Measure.smul_apply,smul_eq_mul] at hh
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top Q A)) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at ht
  exact ht

end PlanarLJ.Cap.Count
