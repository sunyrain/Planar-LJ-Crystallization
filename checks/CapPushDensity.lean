import CapPushPolar
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open scoped ENNReal
open Classical
namespace Riesz

def direction (z : ℂ) := if z = 0 then (1:ℂ) else ‖z‖⁻¹ • z

theorem direction_unit (z : ℂ) : ‖direction z‖ = 1 := by
  rw [direction]
  split
  · exact norm_one
  · rename_i h
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem direction_scale (z : ℂ) : ‖z‖ • direction z = z := by
  rw [direction]
  split
  · rename_i h
    simp [h]
  · rename_i h
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _

theorem direction_measurable : Measurable direction := by
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const (measurable_id.norm.inv.smul measurable_id)

def total (ρ : Measure Pt) (r : Pt → ℂ) :=
  ρ.withDensity (fun x => ENNReal.ofReal ‖r x‖)

/-- Normalize an actual complex density. At points of density zero
the chosen unit vector is immaterial. -/
theorem normalize {r : Pt → ℂ} {ρ : Measure Pt} (hm : Measurable r) (hi : Integrable r ρ) :
    IsFiniteMeasure (total ρ r) ∧ Polar (total ρ r) (direction ∘ r) ∧
      ∀ F : Pt → ℂ, (∫ x, testPair (F x) (r x) ∂ρ) =
        ∫ x, testPair (F x) ((direction ∘ r) x) ∂(total ρ r) := by
  unfold total
  refine ⟨⟨?_⟩,
    ⟨(direction_measurable.comp hm).aestronglyMeasurable,
      Eventually.of_forall (fun x => direction_unit (r x))⟩,?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hi.norm.lintegral_lt_top
  intro F
  rw [integral_withDensity_eq_integral_toReal_smul hm.norm.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (norm_nonneg _),Function.comp_apply]
  conv_lhs => rw [← direction_scale (r x)]
  rw [testPair,testPair,Complex.real_smul,Complex.re_ofReal_mul,Complex.im_ofReal_mul,smul_eq_mul]
  ring

def density (μ ν ρ : Measure Pt) (x : Pt) :=
  (μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal

theorem density_measurable (μ ν ρ : Measure Pt) : Measurable (density μ ν ρ) :=
  (Measure.measurable_rnDeriv μ ρ).ennreal_toReal.sub (Measure.measurable_rnDeriv ν ρ).ennreal_toReal

theorem density_integrable (μ ν ρ : Measure Pt) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (density μ ν ρ) ρ :=
  (integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (ν := ρ)
    (measure_ne_top μ _))).sub (integrableOn_univ.mp
      (Measure.integrableOn_toReal_rnDeriv (ν := ρ) (measure_ne_top ν _)))

theorem density_integral {μ ν ρ : Measure Pt}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] (hμ : μ ≪ ρ) (hν : ν ≪ ρ)
    {f : Pt → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) :
    Integrable (fun x => f x * density μ ν ρ x) ρ ∧
    (∫ x, f x * density μ ν ρ x ∂ρ) = (∫ x, f x ∂μ) - ∫ x, f x ∂ν := by
  have hi := (integrable_rnDeriv_smul_iff hμ).mpr (hf.integrable_of_hasCompactSupport hk)
  have hj := (integrable_rnDeriv_smul_iff hν).mpr (hf.integrable_of_hasCompactSupport hk)
  have he (x : Pt) : f x * density μ ν ρ x =
      (μ.rnDeriv ρ x).toReal • f x - (ν.rnDeriv ρ x).toReal • f x := by
    rw [density,smul_eq_mul,smul_eq_mul]
    ring
  simp_rw [he]
  exact ⟨hi.sub hj,by rw [integral_sub hi hj,integral_rnDeriv_smul hμ,integral_rnDeriv_smul hν]⟩

end Riesz
end PlanarLJ.Cap.Push
