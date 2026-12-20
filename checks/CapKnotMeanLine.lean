import CapKnotMass
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Knothe
open Smooth Quant Slice
open Body
open scoped ContDiff

variable {E K : Set Pt} {g l : ℝ → ℝ} {a b τ : ℝ} {w : Pt → ℝ}
  {T L R : Pt → Pt} {u v : Pt} {t : ℝ}

def centerY (E : Set Pt) := (∫ p in E, p.2) / volume.real E

namespace Source
variable (hf : Source E)
include hf

theorem snd_integrable : IntegrableOn (fun p : Pt => p.2) E :=
  (continuous_snd.continuousOn.integrableOn_compact hf.bounded.isCompact_closure).mono_set subset_closure

theorem snd_integral {w : ℝ → ℝ} (hw : Measurable w) :
    (∫ p in E, w p.2) = ∫ y, width E y * w y := by
  rw [← integral_map measurable_snd.aemeasurable hw.aestronglyMeasurable,
    hf.snd_map,hf.width_density.law_integral]

theorem width_inside :
    ∀ᵐ y, 0 < width E y → cum (width E) y ∈ Set.Ioo 0 (volume.real E) := by
  rw [← hf.width_integral]
  filter_upwards [ae_cum_deriv hf.width_density.integrable] with y hy
  exact hf.width_density.interior hy

theorem width_anchor : ∃ y, cum (width E) y ∈ Set.Ioo 0 (volume.real E) := by
  by_contra h
  have hz : width E =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hf.width_inside] with y hy
    exact le_antisymm (le_of_not_gt fun hp => h ⟨y,hy hp⟩) (width_nonneg E y)
  apply hf.pos.ne'
  rw [← hf.width_integral,integral_congr_ae hz,integral_zero]

variable (hg : Target g a b) (he : (∫ y, g y) = τ^2 * volume.real E)
  (hSpeed : ∀ᵐ y, 0 < width E y → speed (density E τ) g a b y = τ)
  (hFill : ∀ᵐ y, 0 < cum (width E) y → cum (width E) y < volume.real E → 0 < width E y)
include hg he hSpeed hFill

/-- Filling is needed precisely to exclude plateaus on interior
intervals. The primitive formula then rules out singular displacement. -/
theorem affine_interval {x y : ℝ}
    (hx : cum (width E) x ∈ Set.Ioo 0 (volume.real E))
    (hy : cum (width E) y ∈ Set.Ioo 0 (volume.real E)) :
    move (density E τ) g a b y - move (density E τ) g a b x = (y-x)*τ := by
  rw [hg.move_sub (hf.scaled τ) (hf.scaled_eq he),← smul_eq_mul,← intervalIntegral.integral_const]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hSpeed,hFill] with z hs hf' hz
  apply hs
  have hall : cum (width E) z ∈ Set.Ioo 0 (volume.real E) := by
    rcases le_total x y with h|h
    · rw [Set.uIoc_of_le h] at hz
      exact ⟨hx.1.trans_le (hf.width_density.mono hz.1.le),
        (hf.width_density.mono hz.2).trans_lt hy.2⟩
    rw [Set.uIoc_of_ge h] at hz
    exact ⟨hy.1.trans_le (hf.width_density.mono hz.1.le),
      (hf.width_density.mono hz.2).trans_lt hx.2⟩
  exact hf' hall.1 hall.2

theorem affine_fibres : ∃ d : ℝ, ∀ᵐ p ∂volume.restrict E,
    move (density E τ) g a b p.2 = τ*p.2+d := by
  obtain ⟨x,hx⟩ := hf.width_anchor
  refine ⟨move (density E τ) g a b x - τ*x,?_⟩
  filter_upwards [hf.ae_snd hf.width_inside] with p hp
  linarith only [hf.affine_interval hg he hSpeed hFill hx hp]

end Source

theorem centerY_zero (hs : ∀ p ∈ K, -p ∈ K) : centerY K = 0 := by
  have he : (fun p : Pt => -p) ⁻¹' K = K :=
    Set.ext fun p => ⟨fun hp => (neg_neg p) ▸ hs (-p) hp,hs p⟩
  have hh := (Measure.measurePreserving_neg (volume : Measure Pt)).setIntegral_preimage_emb
    (MeasurableEquiv.neg Pt).measurableEmbedding (fun p => p.2) K
  change (∫ p in (fun p : Pt => -p) ⁻¹' K, (-p).2) = ∫ p in K, p.2 at hh
  simp only [he,Prod.snd_neg,integral_neg] at hh
  rw [centerY,show (∫ p in K, p.2) = 0 by linarith only [hh],zero_div]

end PlanarLJ.Cap.Knothe
