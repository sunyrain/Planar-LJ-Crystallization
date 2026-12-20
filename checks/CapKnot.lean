import CapKnotParts
import CapSliceLeft
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Knothe
open Smooth Quant Slice

variable {E K : Set Pt} {g l : ℝ → ℝ} {a b τ : ℝ} {w : Pt → ℝ}

theorem convex_goal (hk : IsCompact K) (hc : Convex ℝ K) (ha : 0 < volume.real K) :
    Goal K (width K) (Slice.left K) (low K) (high K) :=
  ⟨Slice.target hk hc ha,width_measurable hk.measurableSet,Slice.left_measurable hk,
    hk.isBounded,fun _ hy _ ht => Slice.along hk hc ha hy ht⟩

theorem horizontal_support (hf : Source E) (c : ℝ → ℝ) (w : Pt → ℝ) :
    (∫ p in E, w p * horizontal E c p) = ∫ p, w p * horizontal E c p := by
  rw [← integral_indicator hf.meas]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  by_cases hp : p ∈ E
  · rw [Set.indicator_of_mem hp]
  have hh : p.1 ∉ fiber E p.2 := hp
  simp [hp,horizontal,row,hh]

namespace Goal
variable (hg : Goal K g l a b) (hf : Source E) (ht : 0 < τ)
  (he : (∫ t, g t) = τ^2 * volume.real E)
include hg hf ht he

theorem test_gap (hw : Test w) :
    IntegrableOn (fun p => w p * gap E g a b τ p) E :=
  (hg.gap_integrable hf he ht).bdd_mul hw.smooth.continuous.aestronglyMeasurable
    (hw.cpt.exists_bound_of_continuous hw.smooth.continuous)

theorem tested (hw : Test w) :
    2*τ * (∫ p in E, w p) + (∫ p in E, w p * gap E g a b τ p) =
      (∫ p, w p * horizontal E (targetWidth E g a b τ) p) +
        ∫ p in E, w p * speed (density E τ) g a b p.2 := by
  have hu := (hg.horizontal_integrable hf τ).bdd_mul hw.smooth.continuous.aestronglyMeasurable
    (hw.cpt.exists_bound_of_continuous hw.smooth.continuous)
  have hv := column_test hw (hg.vertical_integrable hf he)
  rw [← integral_const_mul,← integral_add (hw.integrable.integrableOn.const_mul _)
    (hg.test_gap hf ht he hw),← horizontal_support hf,← integral_add hu.integrableOn hv.integrableOn]
  apply setIntegral_congr_ae hf.meas
  apply Eventually.of_forall
  intro p hp
  rw [gap_eq ht hp]
  ring

/-- Distributional divergence for a triangular transport. On the source
the arithmetic-geometric mean defect is exact, and the only contribution
discarded is the nonnegative vertical derivative off the source. -/
theorem divergence (hw : Test w) (hn : ∀ p, 0 ≤ w p) :
    2*τ * (∫ p in E, w p) + (∫ p in E, w p * gap E g a b τ p) ≤
      -(∫ p, diff e₁ w p * (transport E g l a b p).1 +
        diff e₂ w p * (transport E g l a b p).2) := by
  rw [hg.tested hf ht he hw,integral_add (hg.test_fst hf (hw.partialD e₁))
    (hg.test_snd hf (hw.partialD e₂)),hg.horizontal_parts hf he hw,hg.vertical_parts hf he hw,
    ← neg_add,neg_neg]
  apply add_le_add_left
  apply setIntegral_le_integral (column_test hw (hg.vertical_integrable hf he))
  have hs : ∀ᵐ p : Pt, 0 ≤ speed (density E τ) g a b p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (hg.speed_nonneg hf he)
  exact hs.mono fun p hp => mul_nonneg (hn p) hp

end Goal

end PlanarLJ.Cap.Knothe
