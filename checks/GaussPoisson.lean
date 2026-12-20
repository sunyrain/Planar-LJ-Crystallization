import GaussReal
import GaussIntegral
import GaussBox
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {a z : α → ℂ}

theorem Admissible.dilation (h : Admissible μ a z) (hs : Sector μ z)
    {B : Bulk ℝ} (hb : B.correct) {t : ℝ} (ht : 0 < t) :
    HasSum (fun p => values μ a z (form p/t) -
      t * values μ (dualAmp B.b a z) (partner B.b ∘ z) (t*form p)) 0 := by
  have h₁ := h.lattice_sum hb (inv_pos.mpr ht)
  have h₂ := ((h.dual hs hb.1).lattice_sum hb ht).mul_left (t:ℂ)
  have he : (∫ x, a x * theta ((↑t:ℂ)⁻¹*z x) ∂μ) =
      (t:ℂ) * ∫ x, dualAmp B.b a z x * theta (t*((partner B.b ∘ z) x)) ∂μ := by
    have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hb' : (B.b:ℂ) ≠ 0 := by exact_mod_cast hb.1.ne'
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h.pos] with x hx
    have hz := nz hx
    have ha : 0 < ((↑t:ℂ)⁻¹*z x).re := by
      rw [← Complex.ofReal_inv,Complex.re_ofReal_mul]
      exact mul_pos (inv_pos.mpr ht) hx
    rw [theta_dual hb ha,Function.comp_apply,dualAmp,
      show partner B.b ((↑t:ℂ)⁻¹*z x) = t * partner B.b (z x) by
        unfold partner; field_simp]
    field_simp
  rw [Complex.ofReal_inv] at h₁
  rw [he] at h₁
  have hd := h₁.sub h₂
  rw [sub_self] at hd
  simpa only [Complex.reCLM_apply,Complex.sub_re,Complex.re_ofReal_mul,Complex.zero_re,
    inv_mul_eq_div,values] using Complex.reCLM.hasSum hd

def AllDilations (H V : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → HasSum (fun p => H (form p/t) - t*V (t*form p)) 0

theorem AllDilations.boxes {B : Bulk ℝ} (hb : B.correct) {H V : ℝ → ℝ}
    (h : AllDilations H V) : Poisson B H V := by
  filter_upwards [lt_mem_nhds zero_lt_one] with t ht
  exact lattice_limit (f := fun s => H (s/t) - t * V (t*s)) hb (h t ht)

end PlanarLJ.Spectral
