-- SPDX-License-Identifier: CC-BY-4.0
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Scalar steps in Part III. The geometric and analytic hypotheses are
   established in the paper, including the matrix and lattice arguments. -/
namespace SurfaceBounds

/-- Contributions of the inserted unit weights in Section 27. -/
theorem projected_gap {d : ℝ} (h₁ : d ≤ 0.855+2*1.055) :
    (5*d)/(3*0.855) ≤
      if d < 2*0.855 then 4 else if d < 3*0.855 then 5 else (6:ℝ) := by
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 3*0.855)).2
  split_ifs <;> linarith

/-- E is half of the original quadratic form. The displayed test adds
    nonnegative masses and uses nonpositive off-diagonal terms. -/
theorem kernel_gain {E S : ℝ}
    (test : 0 ≤ E - 0.572*(0.572/4.095)*S + (4.095/2)*(0.572/4.095)^2*S) :
    0.572^2/(2*4.095)*S ≤ E := by linarith

theorem inradius :
    (0.521433:ℝ) < 0.44356+0.572^2/(2*4.095)*5/(3*0.855) := by norm_num

theorem surface_sq {m b : ℝ} (hm : 0.521433 ≤ m) (hb : 0.8660254 ≤ b) :
    (1.72015:ℝ)^2 < 4*Real.pi*b*m^2 := by
  have hπ : (3.1415926:ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hbm : 0.8660254*0.521433^2 ≤ b*m^2 :=
    mul_le_mul hb (by nlinarith) (by norm_num) (by linarith)
  linarith [mul_le_mul hπ.le hbm (by norm_num) Real.pi_pos.le]

/-- Elastic surface inequality on each Fourier mode in Section 40. -/
theorem trace_positive (u v : ℝ) :
    0 ≤ ((1/2)*(1/2+2)*(u^2+v^2)+2*u*v)/(1+1/2) := by
  apply div_nonneg _ (by norm_num)
  nlinarith [sq_nonneg (u+v), sq_nonneg u, sq_nonneg v]

theorem path_coefficients (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1/3) :
    (1+x)*(1-3*x/4) ≤ 49/48 ∧ (1+x)*3*x/4 ≤ 1/3 := by
  constructor
  · nlinarith [sq_nonneg (x-1/6)]
  · nlinarith

/-- Inputs are the triangle estimate, top-edge half weight and nonnegativity. -/
theorem half_plane {A Aw B Bw : ℝ} (h₁ : Aw ≤ 8*Bw) (h₂ : A ≤ 2*Aw)
    (h₃ : Bw ≤ B) : A ≤ 16*B := by linarith

/-- Per-period energy difference, with the first variation removed. -/
theorem supercell_gap {E B short long : ℝ} (hb : 0 ≤ B)
    (he : 2*E = short+long)
    (hs : (69*(1-0.04)^2-0.78*16)*B ≤ short)
    (hl : -(2.4+3.88+0.013*11)^2/0.988^8*B ≤ long) :
    2*B ≤ E := by linarith

theorem row_error {R V D : ℝ} (h : (70:ℝ)*V^2/2 - R*V ≤ -D) :
    D ≤ R^2/140 := by nlinarith [sq_nonneg (70*V-R)]

end SurfaceBounds

#print axioms SurfaceBounds.projected_gap
#print axioms SurfaceBounds.kernel_gain
#print axioms SurfaceBounds.surface_sq
#print axioms SurfaceBounds.trace_positive
#print axioms SurfaceBounds.path_coefficients
#print axioms SurfaceBounds.supercell_gap
#print axioms SurfaceBounds.row_error
