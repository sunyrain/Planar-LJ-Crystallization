import CapOptBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Optimum

open Smooth Knothe Body Slice Calibration
open scoped ContDiff
variable {E K : Set Pt} {τ a b s t r : ℝ} {T R L : Pt → Pt} {g w f : Pt → ℝ} {u v : Pt}

open Quant

/-- Equality kills the nonnegative arithmetic-geometric mean
remainder pointwise on every nonempty row of positive measure. -/
theorem Sharp.speed (h : Sharp E K τ) :
    ∀ᵐ y, 0 < width E y →
      Quant.speed (density E τ) (width K) (low K) (high K) y = τ := by
  have hf := h.source
  have hk := h.target
  have he := (width_integral hk.compact).trans h.area
  have hg := convex_goal hk.compact hk.convex hk.positive
  let G := gap E (width K) (low K) (high K) τ
  let V := transport E (width K) (Slice.left K) (low K) (high K)
  let f := fun p => 2*τ + G p
  have hi : IntegrableOn G E := hg.gap_integrable hf he h.pos
  have ht : IntegrableOn (fun _ => 2*τ) E := integrableOn_const hf.bounded.measure_lt_top.ne
  have hw : Calibration.Weak V (E.indicator f) := by
    intro w hw hn
    apply le_trans _ (hg.divergence hf h.pos he hw hn)
    rw [← integral_const_mul,← integral_add (hw.integrable.integrableOn.const_mul (2*τ))
      (hg.test_gap hf h.pos he hw),← integral_indicator hf.meas]
    exact le_of_eq (integral_congr_ae (Eventually.of_forall fun p => by
      by_cases hp : p ∈ E
      · simp only [Set.indicator_of_mem hp]
        unfold f G
        ring
      simp only [Set.indicator_of_notMem hp,mul_zero]))
  have hu := h.ceiling (hg.measurable hf) (hg.mem hf)
    ((integrable_indicator_iff hf.meas).mpr (ht.add hi)) hw
  have hh : (∫ p in E, E.indicator f p) = ∫ p in E, 2*τ + G p := by
    apply setIntegral_congr_fun hf.meas
    exact fun _ hp => Set.indicator_of_mem hp f
  change (∫ p in E, E.indicator f p) ≤ 2*τ*volume.real E at hu
  rw [hh,integral_add ht hi,setIntegral_const,smul_eq_mul] at hu
  have hn := hg.gap_nonneg hf he h.pos
  have hz : (∫ p in E, G p) = 0 :=
    le_antisymm (by linarith only [hu]) (integral_nonneg_of_ae hn)
  apply (hg.gap_zero_iff hf he h.pos).mp
  exact (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz

end Optimum

end PlanarLJ.Cap
