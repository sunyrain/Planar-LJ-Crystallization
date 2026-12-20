import CapBody
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Speed

variable {v : ℝ}

def upper (v : ℝ) := (1+|v|)*(3+v^2)/24
def slope (v : ℝ) := 3*(1+v)/(3-v)
def velocity (v : ℝ) := slope v*(1-upper v)-v

/-- A quadratic certificate in the absolute normalized ordinate. -/
theorem square (hv : |v| ≤ 1) :
    velocity v ^ 2 + (1+|v|)^2/12 ≤ (16/27)^2 * (3+v^2) := by
  have hl := (abs_le.mp hv).1
  have hr := (abs_le.mp hv).2
  have hn : 0 < 3-v := by linarith only [hr]
  have he : velocity v * (3-v) = 3*(1+v)*(1-upper v)-v*(3-v) := by
    unfold velocity slope
    field_simp
  have hb : 0 ≤ velocity v := by
    apply nonneg_of_mul_nonneg_left _ hn
    rw [he]
    have hs : v^2 ≤ 1 := by nlinarith only [hv,sq_abs v,abs_nonneg v]
    have hu : upper v ≤ 1/3 := by
      unfold upper
      linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+|v| by positivity),hv]
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+v by linarith only [hl]),
      sq_nonneg v,hr]
  have hd : velocity v ≤ 1-(1-|v|)^2/8 := by
    apply le_of_mul_le_mul_right _ hn
    rw [he,upper]
    -- The two terms below equal 8(3-v) times the claimed gap.
    have hw := sub_nonneg.mpr hv
    have hwv := sub_nonneg.mpr (le_abs_self v)
    have h₁ : 0 ≤ |v| * (1-|v|)^2*(|v|+5) := by positivity
    have h₂ : 0 ≤ (|v|-v)*(1-|v|)*(|v|^2+3*|v|+4) := by positivity
    linear_combination 1/8*h₁ + 1/8*h₂ + ((1+v)*(1+|v|)-8)/8*sq_abs v
  have hx := pow_le_pow_left₀ hb hd 2
  have he : (1-|v|)^2 ≤ 1 := by
    nlinarith only [hv,abs_nonneg v]
  have ht := mul_nonneg (sq_nonneg (1-|v|)) (sub_nonneg.mpr he)
  linarith only [hx,ht,sq_nonneg (23431*|v|-14823),sq_abs v]

end Speed

end PlanarLJ.Cap
