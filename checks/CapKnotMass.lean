import CapKnotBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Knothe
open Smooth Quant Slice

variable {E K : Set Pt} {g l : ℝ → ℝ} {a b τ : ℝ} {w : Pt → ℝ}

namespace Source
variable (hf : Source E)
include hf

theorem snd_map : (volume.restrict E).map Prod.snd = law (width E) := by
  ext S hS
  rw [Measure.map_apply measurable_snd hS,Measure.restrict_apply (measurable_snd hS),
    law,withDensity_apply _ hS,← lintegral_indicator hS]
  change (volume.prod volume) _ = _
  rw [Measure.prod_apply_symm ((measurable_snd hS).inter hf.meas)]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ S
  · have hh : (fun x => (x,y)) ⁻¹' (Prod.snd ⁻¹' S ∩ E) = fiber E y := by
      ext x
      simp [fiber,hy]
    rw [hh,Set.indicator_of_mem hy,width,Measure.real,
      ENNReal.ofReal_toReal (hf.fiber_bounded _).measure_lt_top.ne]
  have hh : (fun x => (x,y)) ⁻¹' (Prod.snd ⁻¹' S ∩ E) = ∅ := by
    ext x
    simp [hy]
  rw [hh,Set.indicator_of_notMem hy,measure_empty]

theorem ae_snd {P : ℝ → Prop} (h : ∀ᵐ y, 0 < width E y → P y) :
    ∀ᵐ p ∂volume.restrict E, P p.2 := by
  apply ae_of_ae_map measurable_snd.aemeasurable
  rw [hf.snd_map]
  exact hf.width_density.law_ae.mpr h

theorem ae_snd_iff {P : ℝ → Prop} (hm : MeasurableSet {y | P y}) :
    (∀ᵐ p ∂volume.restrict E, P p.2) ↔ (∀ᵐ y, 0 < width E y → P y) := by
  rw [← ae_map_iff measurable_snd.aemeasurable hm,hf.snd_map,hf.width_density.law_ae]

end Source

theorem column_on {s : ℝ → ℝ} (hs : Integrable s) (hm : MeasurableSet E) (hb : Bornology.IsBounded E) :
    IntegrableOn (fun p : Pt => s p.2) E := by
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  let I := Set.Icc (-C) C
  have hi : Integrable (I.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  refine (hi.mul_prod hs).integrableOn.congr_fun ?_ ?_
  · intro p hp
    have hx : p.1 ∈ I :=
      abs_le.mp (show |p.1| ≤ C from (norm_fst_le p).trans (hC p hp))
    simp only [Set.indicator_of_mem hx,one_mul]
  · exact hm


def horizontal (E : Set Pt) (c : ℝ → ℝ) (p : Pt) := c p.2 / width E p.2 * row E p.2 p.1

namespace Source
variable (hf : Source E)
include hf

theorem horizontal_meas {c : ℝ → ℝ} (hc : Measurable c) :
    Measurable (horizontal E c) := by
  have hr : Measurable (fun p : Pt => row E p.2 p.1) :=
    (measurable_const (a:=(1:ℝ))).indicator hf.meas
  exact ((hc.div (width_measurable hf.meas)).comp measurable_snd).mul hr

theorem horizontal_line (c : ℝ → ℝ) (y : ℝ) :
    Integrable (fun x => horizontal E c (x,y)) :=
  (hf.row_density y).integrable.const_mul (c y / width E y)

theorem horizontal_norm (c : ℝ → ℝ) (y : ℝ) :
    (∫ x, ‖horizontal E c (x,y)‖) =
      |c y| / width E y * width E y := by
  have hh (x : ℝ) : ‖row E y x‖ = row E y x :=
    Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  simp only [horizontal,norm_mul,hh,integral_const_mul,hf.row_integral]
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (width_nonneg E y)]

theorem horizontal_integrable {c : ℝ → ℝ} (hc : Measurable c)
    (hb : ∃ B, ∀ y, |c y| ≤ B) : Integrable (horizontal E c) := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨C,hC⟩ := hf.bounded.exists_norm_le
  let I := Set.Icc (-C) C
  have hi : Integrable (I.indicator (fun _ => B)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  refine (integrable_prod_iff' (hf.horizontal_meas hc).aestronglyMeasurable).mpr
    ⟨Eventually.of_forall (hf.horizontal_line c),?_⟩
  simp_rw [hf.horizontal_norm]
  apply hi.mono' (((continuous_abs.measurable.comp hc).div (width_measurable hf.meas)).mul
    (width_measurable hf.meas)).aestronglyMeasurable
  apply Eventually.of_forall
  intro y
  by_cases hy : y ∈ I
  · rw [Set.indicator_of_mem hy]
    by_cases hz : width E y = 0
    · simpa [hz] using (abs_nonneg (c y)).trans (hB y)
    rw [div_mul_cancel₀ _ hz,Real.norm_eq_abs,Function.comp_apply,abs_abs]
    exact hB y
  have hh : fiber E y = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hy
    (abs_le.mp (show |y| ≤ C from (norm_snd_le (x,y)).trans (hC (x,y) hx)))
  simp [width,hh,hy]

end Source

end PlanarLJ.Cap.Knothe
