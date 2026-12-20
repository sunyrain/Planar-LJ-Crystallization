import CapSpeedBound
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Speed

variable {v d h ρ x y t R M : ℝ}

local notation "k" => Real.sqrt 3

structure Height (x y R d : ℝ) : Prop where
  cut : k*|y| < x
  inner : k*(x^2+y^2) ≤ 2*x*R
  outer : k*R ≤ 2*x
  change : 2*(x-k*|y|)*d = x^2+y^2-R^2

structure Support (x y R t : ℝ) : Prop where
  side : (k*x-y)*t ≤ x+k*y
  ray : R*(k+t) ≤ 2*(x+t*y)

theorem Height.xpos (a : Height x y R d) : 0 < x := lt_of_le_of_lt (by positivity) a.cut

private theorem k_sq : k^2 = 3 := Real.sq_sqrt (by norm_num)

theorem Height.motion (a : Height x y R d) :
    Motion (k*y/x) (k*R/x) (d/x) := by
  have hx := a.xpos
  constructor
  · rw [abs_div,abs_mul,abs_of_pos hx,abs_of_pos (by positivity : 0 < k),div_lt_iff₀ hx,one_mul]
    exact a.cut
  · field_simp
    have h := mul_le_mul_of_nonneg_left a.inner (show 0 ≤ k by positivity)
    linear_combination h - x^2 * k_sq
  · exact (div_le_iff₀ hx).mpr a.outer
  · rw [abs_div,abs_mul,abs_of_pos hx,abs_of_pos (by positivity : 0 < k)]
    field_simp
    linear_combination 3 * a.change + (R^2-y^2) * k_sq

theorem Support.plane (b : Support x y R t) (hx : 0 < x) :
    Plane (k*y/x) (k*R/x) (k*t) := by
  constructor
  · field_simp
    linear_combination 3 * b.side - y*t * k_sq
  · field_simp
    linear_combination 3 * b.ray + (R*t-2*t*y) * k_sq

/-- At either end of a horizontal fibre the Euclidean speed is at
most 16/27 of the radius of the outer endpoint. -/
theorem Height.speed (a : Height x y R d) (b : Support x y R t) (c : Support x (-y) R (-t)) :
    (t*(x-d)-y)^2 + d^2 ≤ (16/27)^2*(x^2+y^2) := by
  have hx := a.xpos
  have hd := c.plane hx
  rw [mul_neg,neg_div,mul_neg] at hd
  have he := a.motion.norm (b.plane hx) hd
  field_simp at he
  linarith only [he,congrArg (fun z => (t*(x-d)-y)^2*z) k_sq,
    congrArg (fun z => y^2*z) k_sq]

theorem Height.vertical (a : Height x y R d) :
    4*d^2 ≤ (1/3)*(x^2+y^2) := by
  have hx := a.xpos
  have hh := a.motion.d_abs
  rw [abs_div,abs_div,abs_mul,abs_of_pos hx,abs_of_pos (by positivity : 0 < k)] at hh
  field_simp at hh
  have ht : 6 * |d| ≤ x+k*|y| := by linarith only [hh]
  have hv := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,sq_abs] at hv
  have he : (x+k*|y|)^2 ≤ 3*(x^2+y^2) := by
    have h := sq_nonneg (x-k*|y|)
    have hu := mul_nonneg (sub_nonneg.mpr a.cut.le) (show 0 ≤ x+k*|y| by positivity)
    nlinarith only [h,hu,show (k*|y|)^2 = 3*y^2 by rw [mul_pow,k_sq,sq_abs]]
  linarith only [he,hv]

end Speed

end PlanarLJ.Cap
