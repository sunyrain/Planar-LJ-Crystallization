-- SPDX-License-Identifier: CC-BY-4.0
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Scalar steps in Parts III and IV. The geometric and analytic hypotheses are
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

/-- Geometric part of the comparison, using the two trace inputs. -/
theorem terrace_edges {A B M N R J T : ℝ}
    (j : J ≤ 43*M+6*N+2*R) (t : T ≤ 6*(M+N))
    (cover : A - 4*0.013^2*J-12*0.013^2*T ≤
        13*(2*B+2*0.013^2*(J+T))) :
    A ≤ 26*B + 0.013^2*(1518*M+408*N+60*R) := by
  linarith

/-- Assembly of the near-site strip estimate. All remainders are doubled
    in the Taylor bounds, but the reference and frozen changes are not. -/
theorem tilted_period {E H C F S L A B M N R : ℝ}
    (m : 0 ≤ M) (n : 0 ≤ N) (r : 0 ≤ R) (b : 0 ≤ B)
    (decomp : E-H = C+F+S+L)
    (frozen : 0.498*M+0.996*(N+R) ≤ F)
    (profile : -(0.214*M+0.217*N) ≤ C)
    (korn : A ≤ 26*B + 0.013^2*(1518*M+408*N+60*R))
    (short : 45.9*B - 0.832*A - 0.001*M ≤ 2*S)
    (long : -(7.52*B+0.006*A+400*0.013^2*0.188*(3.47*M+8*N)) ≤ 2*L) :
    H + 0.15*M + 0.65*(N+R)+8*B ≤ E := by
  linarith

theorem endpoint_displacement {d t r : ℝ} (hr : 0 < r) (ht : t ≤ r)
    (h : d ≤ 2*(0.1+4*0.008)*(t-1)+1.155*r*(0.1+11*0.008)) :
    d < 0.5*r := by linarith

theorem rare_bonds {E H B m n L D : ℝ}
    (hl : L ≤ 10*D) (hd : 0 ≤ D)
    (h : 5*B - 300*D - (43000+64*25/0.008)*L ≤ 2*(E-H+4*m+32*n)) :
    H + 5/2*B - 4*m - 32*n - 1250000*D ≤ E := by linarith

/-- The two extreme points of the guaranteed horizontal segment obey
    every support inequality. -/
theorem segment {x y H t s h : ℝ} (hh : 0 ≤ H)
    (hs : |s| ≤ t) (hν : H*|y| + t*|x| ≤ h) :
    s*x+H*y ≤ h := by
  have hx := mul_le_mul_of_nonneg_right hs (abs_nonneg x)
  have hy := mul_le_mul_of_nonneg_left (le_abs_self y) hh
  have hxy := le_abs_self (s*x)
  rw [abs_mul] at hxy
  linarith

end SurfaceBounds

#print axioms SurfaceBounds.terrace_edges
#print axioms SurfaceBounds.tilted_period
#print axioms SurfaceBounds.endpoint_displacement
#print axioms SurfaceBounds.rare_bonds
#print axioms SurfaceBounds.segment

#print axioms SurfaceBounds.projected_gap
#print axioms SurfaceBounds.kernel_gain
#print axioms SurfaceBounds.surface_sq
#print axioms SurfaceBounds.trace_positive
#print axioms SurfaceBounds.path_coefficients
#print axioms SurfaceBounds.supercell_gap
#print axioms SurfaceBounds.row_error
