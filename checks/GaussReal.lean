import GaussPlane
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

open FourierTransform
open scoped ComplexConjugate
variable {α : Type} [MeasurableSpace α] {μ : Measure α} {a z : α → ℂ}

def values (μ : Measure α) (a z : α → ℂ) (s : ℝ) : ℝ := (mix μ a z s).re

theorem radial_eq (μ : Measure α) (a z : α → ℂ) (v : ℂ) :
    radial (values μ a z) v = ↑(liftPlane μ a z v).re := by
  simp [radial,values,liftPlane,norm2,dot,Complex.sq_norm,Complex.normSq_apply]

theorem oscill_int {F : ℂ → ℂ} (hi : Integrable F) (v : ℂ) : Integrable (fun z => oscill v z * F z) := by
  refine hi.norm.mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact (show Continuous (oscill v) by unfold oscill; fun_prop).aestronglyMeasurable.mul hi.1
  · rw [norm_mul,oscill_norm,one_mul]

private theorem re_transform {F : ℂ → ℂ} (hi : Integrable F) (w : ℂ)
    (he : 𝓕 F (-w) = 𝓕 F w) :
    𝓕 (fun z => (↑(F z).re : ℂ)) w = ↑(𝓕 F w).re := by
  have ha := oscill_int hi
  have hc (v : ℂ) : (∫ z, oscill v z * F z) = 𝓕 F v := by
    rw [Real.fourierIntegral_eq']; rfl
  have hid (z : ℂ) :
      oscill w z * ↑(F z).re = (oscill w z * F z + conj (oscill (-w) z * F z))/2 := by
    have h : conj (oscill (-w) z) = oscill w z := by
      unfold oscill
      rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,inner_neg_right]
      push_cast
      congr 1
      ring
    rw [map_mul,h,← mul_add,Complex.add_conj]
    push_cast
    ring
  rw [Real.fourierIntegral_eq']
  change (∫ z, oscill w z * ↑(F z).re) = _
  simp_rw [hid]
  have hi' : Integrable (fun z => conj (oscill (-w) z * F z)) := by
    apply (ha (-w)).norm.mono'
    · exact Complex.continuous_conj.comp_aestronglyMeasurable (ha (-w)).1
    · exact Eventually.of_forall fun z => (Complex.norm_conj _).le
  rw [integral_div,integral_add (ha w) hi',integral_conj,hc,hc,he,Complex.add_conj]
  push_cast
  ring

variable [SFinite μ]

omit [SFinite μ] in
theorem Admissible.radial_cont (h : Admissible μ a z) :
    Continuous (radial (values μ a z)) := by
  simp_rw [funext (radial_eq μ a z)]
  exact Complex.continuous_ofReal.comp (Complex.continuous_re.comp h.plane_cont)

theorem Admissible.radial_int (h : Admissible μ a z) :
    Integrable (radial (values μ a z)) := by
  rw [funext (radial_eq μ a z)]
  exact h.plane_int.re.ofReal

theorem Admissible.real_transform (h : Admissible μ a z) {b : ℝ} (hb : 0 < b) :
    𝓕 (radial (values μ a z)) =
      radial (physical b (values μ (dualAmp b a z) (partner b ∘ z))) := by
  funext w
  rw [funext (radial_eq μ a z),re_transform h.plane_int w (by
    rw [h.plane_fourier,h.plane_fourier,liftPlane,liftPlane,norm_neg]),h.plane_fourier]
  simp only [liftPlane,← rescale_mix b μ a z _ hb,Complex.re_ofReal_mul,radial,physical,
    values,norm2,dot,Complex.sq_norm,Complex.normSq_apply]

theorem Admissible.physical_int (h : Admissible μ a z) (hs : Sector μ z)
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : Pt => physical b (values μ (dualAmp b a z) (partner b ∘ z))
      (norm2 ξ)) volume := by
  apply (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mp
  apply (h.dual hs zero_lt_one).plane_int.re.congr
  refine Eventually.of_forall fun v => ?_
  change (liftPlane μ (dualAmp 1 a z) (partner 1 ∘ z) v).re =
    physical b (values μ (dualAmp b a z) (partner b ∘ z)) (norm2 (v.re,v.im))
  rw [liftPlane,← rescale_mix b μ a z _ hb,Complex.re_ofReal_mul,Complex.sq_norm,
    Complex.normSq_apply]
  rfl

end PlanarLJ.Spectral
