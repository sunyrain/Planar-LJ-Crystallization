import WindowAudit.Sector
import Mathlib.Tactic.LinearCombination

/-! Algebra of the Fourier symbol (D.1), and the surface displacement (E.2).
    The three side lengths in heron_weights can be chords in the complex plane. -/

noncomputable section
namespace WindowAudit

theorem heron_weights (x y z : ℝ) (h0 : 0 ≤ x+y+z)
    (hx : x ≤ y+z) (hy : y ≤ x+z) (hz : z ≤ x+y) :
    (x^2+y^2+z^2)^2 ≤ 4*(x^2*y^2+y^2*z^2+z^2*x^2) := by
  rw [← sub_nonneg]
  convert mul_nonneg (mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr hx))
    (sub_nonneg.mpr hy)) (sub_nonneg.mpr hz) using 1
  ring

/-- The three lines are (1,0), (1/2,b), (-1/2,b), with b^2 = 3/4. -/
theorem symbol_unit (X Y Z b x y : ℝ) (hb : b^2 = 3/4)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (h : (X+Y+Z)^2 ≤ 4*(X*Y+Y*Z+Z*X)) :
    (X+Y+Z)/4*(x^2+y^2) ≤ X*x^2+Y*(x/2+b*y)^2+Z*(-x/2+b*y)^2 := by
  let A := 3*X/4
  let C := (2*Y+2*Z-X)/4
  let B := (Y-Z)*b/2
  have hdet : 0 ≤ A*C-B^2 := by
    unfold A C B
    linear_combination 3/16*h + (Y-Z)^2/4*hb
  have hc : 0 ≤ C := by
    unfold C
    by_contra! hn
    have h' : 0 < X*(X-2*Y-2*Z) := mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg (Y-Z)]
  have hpos : 0 ≤ A := by unfold A; positivity
  have hcross : (2*B*x*y)^2 ≤ (A*x^2+C*y^2)^2 := by
    linear_combination 4*x^2*y^2*hdet + (sq_nonneg (A*x^2-C*y^2))
  have hsum : 0 ≤ A*x^2+C*y^2 := by positivity
  have hl := le_of_sq_le_sq (a:=-(2*B*x*y))
    (by simpa using hcross : (-(2*B*x*y))^2 ≤ (A*x^2+C*y^2)^2) hsum
  unfold A B C at hl
  linear_combination hl - (Y+Z)*y^2*hb

theorem two_direction_chord (i j u v : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    (i*u+j*v)^2 ≤ (i^2+i*j+j^2)*(u^2+v^2) := by
  have h := mul_nonneg (mul_nonneg hi hj) (add_nonneg (sq_nonneg u) (sq_nonneg v))
  nlinarith only [h,sq_nonneg (i*v-j*u)]

theorem symbol_margin {a z : ℝ} (ha : 1 ≤ a) (hz : z ≤ 6+1/2) :
    4 ≤ (156*a^2-84*a + 3*(12*a-12*a^2))/4 - 28*a*(z-6) := by
  nlinarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ a by linarith)]

theorem second_shell (c s b : ℝ) (h : c^2+s^2 = 1) (hb : b^2 = 3) :
    ((3*c+b*s)/2)*((3*c+b*s)/2-c) + ((3*c-b*s)/2)*((3*c-b*s)/2-c) = 3/2 := by
  linear_combination 3/2*h + s^2/2*hb

theorem half_layer_projection {x s t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    x*((x+s)^2/(1+2*s*x+s^2)) ≤ x^3 + 2*t*(x^2-x^4)+t^2*(x-x^3) := by
  have h₁ : 0 ≤ x*(1-x^2) := mul_nonneg hx (by nlinarith)
  have h₂ : 0 ≤ 2*s*x+s^2 := by positivity
  have hd : 1 ≤ 1+2*s*x+s^2 := by linarith
  have h₃ : 2*s*x+s^2 ≤ 2*t*x+t^2 := by nlinarith
  have h₄ := mul_le_mul_of_nonneg_left
    ((div_le_self h₂ hd).trans h₃) h₁
  have he : x*((x+s)^2/(1+2*s*x+s^2)) =
      x^3 + x*(1-x^2)*((2*s*x+s^2)/(1+2*s*x+s^2)) := by
    field_simp
    ring
  rw [he]
  linarith

theorem trial_saving {B C b : ℝ} (hB : 425/1000 ≤ B) (hC : C ≤ 57)
    (hb : 0 < b) (hb' : b ≤ 867/1000) :
    91/100000 < (B*(3/800)-C*(3/800)^2)/b := by
  rw [lt_div_iff₀ hb]
  linarith

theorem trial_gap {b : ℝ} (hb : 866/1000 ≤ b) :
    3/1000 < 2 * Real.sqrt (Real.pi*b) * (91/100000) := by
  have hp : 314/100 ≤ Real.pi := by linarith [Real.pi_gt_d2]
  have h1 := mul_le_mul hp hb (by norm_num) (by positivity)
  have h2 := Real.sq_sqrt (show 0 ≤ Real.pi*b by linarith only [h1])
  nlinarith [Real.sqrt_nonneg (Real.pi*b)]

end WindowAudit
