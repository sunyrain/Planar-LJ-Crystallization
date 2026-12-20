import CapSpeedMotion
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Speed

variable {v d h ρ x y t R M : ℝ}

private theorem factor (a : Motion v ρ d) (b : Plane v ρ h) (hn : 0 ≤ h) :
    h*(1-v)*(3-v) ≤ 2*(3+h)*(1-|v|) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp a.sector
  have hc : 4*h ≤ (1+v)*(3+h) := by linarith only [b.corner]
  have ht : 0 ≤ (1-v)*(3-v) := mul_nonneg (by linarith only [hu]) (by linarith only [hu])
  have h₁ : (1+|v|)*(3-v) ≤ 8 := by
    exact (mul_le_mul (by linarith only [a.sector] : 1+|v| ≤ 2)
      (by linarith only [hl] : 3-v ≤ 4) (by linarith only [hu]) (by norm_num)).trans_eq
        (by norm_num)
  have h₂ : 0 ≤ (3+h)*(1-|v|) := mul_nonneg (by positivity) (sub_nonneg.mpr a.sector.le)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 by norm_num)
  calc
    _ = 4*h*((1-v)*(3-v)) := by ring
    _ ≤ (1+v)*(3+h)*((1-v)*(3-v)) := mul_le_mul_of_nonneg_right hc ht
    _ = (1+|v|)*(3-v)*((3+h)*(1-|v|)) := by
      linear_combination (3-v)*(3+h) * sq_abs v
    _ ≤ 8*((3+h)*(1-|v|)) := mul_le_mul_of_nonneg_right h₁ h₂
    _ = _ := by ring

theorem Motion.upper_bound (a : Motion v ρ d) (b : Plane v ρ h) :
    h*(1-d)-v ≤ velocity v := by
  have hl := abs_lt.mp a.sector
  have hp : 0 < 3-v := by linarith only [hl.2]
  have ht : h ≤ slope v := (le_div_iff₀ hp).mpr (by linarith only [b.corner])
  have hb : upper v ≤ 1/3 := by
    have hs : v^2 ≤ 1 := by nlinarith only [a.sector,abs_nonneg v,sq_abs v]
    unfold upper
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+|v| by positivity),a.sector]
  unfold velocity
  refine sub_le_sub ?_ le_rfl
  rcases le_total h 0 with hn|hn
  · have hs : 0 ≤ slope v := le_of_mul_le_mul_left
      (show (3-v)*0 ≤ (3-v)*slope v by
        rw [slope,mul_div_cancel₀ _ hp.ne']
        linarith only [hl.1]) hp
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg hn (by linarith only [a.d_le,hb]))
      (mul_nonneg hs (by linarith only [hb]))
  have he : h*(upper v-d) ≤ 2/3*(slope v-h) := by
    have hz := sub_pos.mpr a.sector
    apply le_of_mul_le_mul_left _ (show 0 < 3*(3+h)*(1-|v|) by positivity)
    linear_combination h * a.support_gap b hn +
      mul_le_mul_of_nonneg_right (factor a b hn) (sub_nonneg.mpr ht)
  linarith only [he,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ht)]

theorem Motion.norm (a : Motion v ρ d) (b : Plane v ρ h) (c : Plane (-v) ρ (-h)) :
    (h*(1-d)-v)^2 + 3*d^2 ≤ (16/27)^2 * (3+v^2) := by
  have hd : 3*d^2 ≤ (1+|v|)^2/12 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) a.d_abs 2
    rw [sq_abs] at hh
    linarith only [hh]
  rcases le_total 0 (h*(1-d)-v) with hu|hu
  · exact (add_le_add (pow_le_pow_left₀ hu (a.upper_bound b) 2) hd).trans (square a.sector.le)
  have hx : -(h*(1-d)-v) ≤ velocity (-v) := by linarith only [a.flip.upper_bound c]
  have he := pow_le_pow_left₀ (neg_nonneg.mpr hu) hx 2
  have hf := square a.flip.sector.le
  rw [neg_sq] at he
  rw [neg_sq,abs_neg] at hf
  exact (add_le_add he hd).trans hf

end Speed

end PlanarLJ.Cap
