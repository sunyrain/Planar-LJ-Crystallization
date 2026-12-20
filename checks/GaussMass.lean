import GaussSum
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {a z : α → ℂ}

def mix (μ : Measure α) (a z : α → ℂ) (s : ℝ) :=
  ∫ x, a x * atom (z x) s ∂μ

def dualAmp (b : ℝ) (a z : α → ℂ) (x : α) := a x / (b*z x)

structure Admissible (μ : Measure α) (a z : α → ℂ) : Prop where
  ma : Measurable a
  mz : Measurable z
  pos : ∀ᵐ x ∂μ, 0 < (z x).re
  mass : Integrable a μ
  moment : Integrable (fun x => ‖a x‖/(z x).re) μ

def Sector (μ : Measure α) (z : α → ℂ) :=
  ∃ C : ℝ, ∀ᵐ x ∂μ, ‖z x‖ ≤ C*(z x).re

theorem partner_re {b : ℝ} (z : ℂ) :
    (partner b z).re = z.re / (b^2 * ‖z‖^2) := by
  rw [partner,one_div,Complex.inv_re,← Complex.ofReal_pow,Complex.re_ofReal_mul,
    Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_of_nonneg (sq_nonneg b)]
  by_cases h : b = 0
  · simp [h]
  rw [mul_pow]
  field_simp

theorem Admissible.dual (h : Admissible μ a z) (hs : Sector μ z)
    {b : ℝ} (hb : 0 < b) : Admissible μ (dualAmp b a z) (partner b ∘ z) := by
  have ha := h.ma
  have hz := h.mz
  have hma : Measurable (dualAmp b a z) := by unfold dualAmp; fun_prop
  have hmz : Measurable (partner b ∘ z) := by unfold partner Function.comp; fun_prop
  obtain ⟨C,hC⟩ := hs
  refine ⟨hma,hmz,h.pos.mono (fun _ hx => pos_partner hb hx),?_,?_⟩
  · apply (h.moment.div_const b).mono' hma.aestronglyMeasurable
    filter_upwards [h.pos] with x hx
    rw [dualAmp,norm_div,norm_mul,Complex.norm_of_nonneg hb.le,div_div,
      mul_comm b]
    have he := (le_abs_self _).trans (Complex.abs_re_le_norm (z x))
    exact
      div_le_div_of_nonneg_left (norm_nonneg (a x)) (mul_pos hx hb)
        (mul_le_mul_of_nonneg_right he hb.le)
  · apply (h.mass.norm.mul_const (b*C)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    filter_upwards [h.pos,hC] with x hx hc
    have hn := norm_pos_iff.mpr (nz hx)
    rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (div_nonneg (norm_nonneg (dualAmp b a z x))
      (pos_partner hb hx).le),partner_re,dualAmp,norm_div,norm_mul,
      Complex.norm_of_nonneg hb.le]
    calc
      _ = ‖a x‖ * (b * (‖z x‖/(z x).re)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ hx).mpr hc) hb.le) (norm_nonneg _)

theorem Admissible.at_s (h : Admissible μ a z) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x => a x * atom (z x) s) μ := by
  have ha := h.ma
  have hz := h.mz
  apply h.mass.norm.mono' (by unfold atom; fun_prop)
  filter_upwards [h.pos] with x hx
  rw [norm_mul,atom_norm]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [Real.exp_le_one_iff,neg_mul,neg_mul]
  exact neg_nonpos.mpr (by positivity)

theorem rescale_mix (b : ℝ) (μ : Measure α) (a z : α → ℂ) (s : ℝ) (hb : 0 < b) :
    (b:ℂ)*mix μ (dualAmp b a z) (partner b ∘ z) (b^2*s) =
    mix μ (dualAmp 1 a z) (partner 1 ∘ z) s := by
  have h : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [mix,mix,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [dualAmp,partner,Function.comp_apply,atom]
  push_cast
  rw [← mul_assoc]
  congr 1
  · by_cases hx : z x = 0
    · simp [hx]
    field_simp
  congr 1
  by_cases hx : z x = 0
  · simp [hx]
  field_simp

end PlanarLJ.Spectral
