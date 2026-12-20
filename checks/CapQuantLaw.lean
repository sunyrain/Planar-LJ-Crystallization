import CapQuantMove
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
noncomputable section
open MeasureTheory Filter Topology
namespace PlanarLJ.Cap.Quant

def law (f : ℝ → ℝ) := volume.withDensity (fun t => ENNReal.ofReal (f t))

variable {f g w : ℝ → ℝ} {a b x y t : ℝ} {U : Set ℝ}

theorem cum_top (hf : Integrable f) : Tendsto (cum f) atTop (𝓝 (∫ t, f t)) := by
  rw [cum_primitive hf,← intervalIntegral.integral_Iic_add_Ioi
    (b:=0) hf.integrableOn hf.integrableOn]
  exact tendsto_const_nhds.add
    (intervalIntegral_tendsto_integral_Ioi 0 hf.integrableOn tendsto_id)

theorem cum_bot (hf : Integrable f) : Tendsto (cum f) atBot (𝓝 0) := by
  have he : cum f = fun x => cum f 0 - ∫ t in x..(0:ℝ), f t := by
    ext x
    rw [← cum_sub hf]
    ring
  have h := (intervalIntegral_tendsto_integral_Iic (μ:=volume) (f:=f)
    0 hf.integrableOn tendsto_id).const_sub (cum f 0)
  rw [he]
  rwa [show (∫ t in Set.Iic (0:ℝ), f t) = cum f 0 from rfl,sub_self] at h

namespace Density
variable (hf : Density f)
include hf

theorem law_apply (hm : MeasurableSet U) :
    law f U = ENNReal.ofReal (∫ t in U, f t) := by
  rw [law,withDensity_apply _ hm,
    ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn
      (ae_restrict_of_ae hf.nonneg)]

theorem law_univ : law f Set.univ = ENNReal.ofReal (∫ t, f t) := by
  rw [hf.law_apply MeasurableSet.univ,Measure.restrict_univ]

theorem finite : IsFiniteMeasure (law f) :=
  ⟨hf.law_univ.trans_lt ENNReal.ofReal_lt_top⟩

theorem law_ae {P : ℝ → Prop} :
    (∀ᵐ x ∂law f, P x) ↔ ∀ᵐ x, 0 < f x → P x := by
  rw [law,ae_withDensity_iff' hf.integrable.aemeasurable.ennreal_ofReal]
  simp only [← pos_iff_ne_zero,ENNReal.ofReal_pos]

theorem law_integral (w : ℝ → ℝ) :
    (∫ t, w t ∂law f) = ∫ t, f t * w t := by
  rw [law,integral_withDensity_eq_integral_toReal_smul₀
    hf.integrable.aemeasurable.ennreal_ofReal (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [hf.nonneg] with t ht
  rw [ENNReal.toReal_ofReal ht,smul_eq_mul]

theorem law_integrable : Integrable w (law f) ↔ Integrable (fun x => f x * w x) := by
  rw [law,integrable_withDensity_iff_integrable_smul₀'
    hf.integrable.aemeasurable.ennreal_ofReal (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integrable_congr
  filter_upwards [hf.nonneg] with t ht
  rw [ENNReal.toReal_ofReal ht,smul_eq_mul]

theorem cum_cut (t : ℝ) :
    law f (cum f ⁻¹' Set.Iic t) = ENNReal.ofReal (min t (∫ x, f x)) := by
  rcases le_or_gt (∫ x, f x) t with h|h
  · have he : cum f ⁻¹' Set.Iic t = Set.univ :=
      Set.eq_univ_of_forall (fun x => (hf.bounds x).2.trans h)
    rw [he,hf.law_univ,min_eq_right h]
  rw [min_eq_left h.le]
  let S := cum f ⁻¹' Set.Iic t
  change law f S = _
  by_cases hs : S.Nonempty
  · have hc : IsClosed S := isClosed_Iic.preimage (cum_continuous hf.integrable)
    obtain ⟨u,hu⟩ := ((cum_top hf.integrable).eventually_const_lt h).exists
    have hb : BddAbove S := by
      refine ⟨u,fun x hx => ?_⟩
      exact le_of_not_gt fun h' => hu.not_ge ((hf.mono h'.le).trans hx)
    have hm : cum f (sSup S) ≤ t := hc.csSup_mem hs hb
    have he : S = Set.Iic (sSup S) :=
      Set.ext fun _ => ⟨fun hx => le_csSup hb hx,fun hx => (hf.mono hx).trans hm⟩
    have hk : cum f (sSup S) = t := by
      apply hm.eq_or_lt.resolve_right
      intro hn
      have hi := ((cum_continuous hf.integrable).continuousWithinAt
        (s:=Set.Ioi (sSup S))).eventually_lt_const hn
      obtain ⟨x,hx,hx'⟩ := (hi.and self_mem_nhdsWithin).exists
      exact (show sSup S < x from hx').not_ge (le_csSup hb (show x ∈ S from hx.le))
    rw [he,hf.law_apply measurableSet_Iic,show (∫ x in Set.Iic (sSup S), f x) = t from hk]
  have ht : t ≤ 0 := by
    by_contra! hp
    obtain ⟨x,hx⟩ := ((cum_bot hf.integrable).eventually_lt_const hp).exists
    exact hs ⟨x,hx.le⟩
  rw [Set.not_nonempty_iff_eq_empty.mp hs,measure_empty,ENNReal.ofReal_of_nonpos ht]

theorem cum_map :
    (law f).map (cum f) = volume.restrict (Set.Icc 0 (∫ x, f x)) := by
  letI := hf.finite
  apply Measure.ext_of_Iic
  intro t
  have he (m : ℝ) : Set.Iic t ∩ Set.Icc 0 m = Set.Icc 0 (min t m) := by
    ext x
    simp [and_left_comm]
  rw [Measure.map_apply (cum_continuous hf.integrable).measurable measurableSet_Iic,
    hf.cum_cut,Measure.restrict_apply measurableSet_Iic,he,Real.volume_Icc,sub_zero]

theorem fraction_map (hp : 0 < ∫ x, f x) :
    (law f).map (fraction f) =
      ENNReal.ofReal (∫ x, f x) • volume.restrict (Set.Icc (0:ℝ) 1) := by
  letI := hf.finite
  apply Measure.ext_of_Iic
  intro t
  have he : Set.Iic t ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 (min t 1) := by
    ext x
    simp [and_left_comm]
  have ht : fraction f ⁻¹' Set.Iic t = cum f ⁻¹' Set.Iic (t * (∫ x, f x)) :=
    Set.ext fun _ => div_le_iff₀ hp
  rw [Measure.map_apply hf.fraction_continuous.measurable measurableSet_Iic,
    ht,hf.cum_cut,Measure.smul_apply,Measure.restrict_apply measurableSet_Iic,
    he,Real.volume_Icc,sub_zero,smul_eq_mul,← ENNReal.ofReal_mul hp.le,
    mul_min_of_nonneg _ _ hp.le,mul_one,mul_comm _ t]

theorem fraction_integral (hp : 0 < ∫ x, f x) (hw : Measurable w) :
    (∫ x, f x * w (fraction f x)) = (∫ x, f x) * ∫ t in Set.Icc (0:ℝ) 1, w t := by
  rw [← hf.law_integral (fun x => w (fraction f x)),
    ← integral_map hf.fraction_continuous.measurable.aemeasurable hw.aestronglyMeasurable,
    hf.fraction_map hp,integral_smul_measure,ENNReal.toReal_ofReal hp.le,smul_eq_mul]

end Density

namespace Target
variable (hg : Target g a b)
include hg

theorem inverse_cum (hx : x ∈ Set.Icc a b) : inverse g a b (cum g x) = x :=
  hg.strict.injOn (hg.chosen _).1 hx (hg.cum_inverse (hg.bounds x))

theorem ae_interval : ∀ᵐ x ∂law g, x ∈ Set.Icc a b := by
  apply hg.toDensity.law_ae.mpr
  filter_upwards [hg.outside] with x hx hp
  exact of_not_not fun hn => hp.ne' (hx hn)

theorem inverse_map : (volume.restrict (Set.Icc 0 (∫ x, g x))).map (inverse g a b) = law g := by
  rw [← hg.toDensity.cum_map,
    Measure.map_map hg.inverse_continuous.measurable (cum_continuous hg.integrable).measurable]
  exact (Measure.map_congr (show inverse g a b ∘ cum g =ᵐ[law g] id from
    hg.ae_interval.mono fun _ hx => hg.inverse_cum hx)).trans Measure.map_id

variable (hf : Density f) (he : (∫ x, f x) = ∫ x, g x)
include hf he

theorem move_map : (law f).map (move f g a b) = law g := by
  change (law f).map (inverse g a b ∘ cum f) = _
  rw [← Measure.map_map hg.inverse_continuous.measurable (cum_continuous hf.integrable).measurable,
    hf.cum_map,he,hg.inverse_map]

theorem move_integral (hw : Measurable w) :
    (∫ x, f x * w (move f g a b x)) = ∫ y, g y * w y := by
  rw [← hf.law_integral (fun x => w (move f g a b x)),← hg.toDensity.law_integral w,
    ← integral_map (hg.move_continuous hf).measurable.aemeasurable hw.aestronglyMeasurable,
    hg.move_map hf he]

end Target

end PlanarLJ.Cap.Quant
