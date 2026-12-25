-- SPDX-License-Identifier: CC-BY-4.0
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Scalar steps in Parts III to V. The geometric and analytic hypotheses are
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

/-- An ordinary phase increment after clipping, Section 61. -/
theorem cap_clip {b c t q s d f e : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hcost : 3.2*t+1.14*c ≤ b)
    (hpair : s*(d-1) - 1.52*t ≤ q)
    (hs : -0.56 ≤ s) (hs' : s ≤ 0)
    (he : d-1 = f+e) (herr : e ≤ c) :
    s*f ≤ q+0.995*b/2 := by
  have hmul := mul_le_mul_of_nonpos_left herr hs'
  have hcoef := mul_le_mul_of_nonneg_right hs hc
  have hbalance := congrArg (fun x : ℝ => s*x) he
  dsimp only at hbalance
  linarith

/-- A phase crossing at a gap between 1 and 1.10. -/
theorem cap_cross {b c t q s d f : ℝ}
    (hc : 0.60 ≤ c) (ht : 0 ≤ t)
    (hcost : 3.2*t+1.14*c ≤ b)
    (hpair : s*(d-1) - 1.52*t ≤ q)
    (hs : -0.56 ≤ s) (hs' : s ≤ 0)
    (hd : d ≤ 1.10) (hf : -0.30 ≤ f) :
    s*f ≤ q+0.995*b/2 := by
  have hmul := mul_le_mul_of_nonpos_left
    (show d-1-f ≤ 0.40 by linarith) hs'
  linarith

/-- Both edge lower bounds sum this way. The cyclic shift preserves the sum. -/
theorem cap_sum {ι : Type*} (edges : Finset ι) (next : ι → ι)
    (U Q L : ι → ℝ) {base C : ℝ}
    (chain : base + ∑ i ∈ edges, (U i + Q i) ≤ C)
    (localCost : ∀ i ∈ edges, L i ≤ Q i+0.995/2*(U i + U (next i)))
    (balance : ∑ i ∈ edges, U (next i) = ∑ i ∈ edges, U i) :
    base + 0.005*(∑ i ∈ edges, U i) + ∑ i ∈ edges, L i ≤ C := by
  have h := Finset.sum_le_sum localCost
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, balance] at h chain
  linarith

/-- Even negative insertion energy cannot pay for crowding beyond one row. -/
theorem cap_dense {m P g s C R : ℝ}
    (h : P < m) (hg : -0.41 < g) (hs : s < -0.55)
    (hc : m*g + R + s*(P-m) ≤ C) :
    P*g + R + 0.14*(m-P) < C := by
  have hpos := mul_pos (show 0 < g-s-0.14 by linarith) (sub_pos.mpr h)
  linarith

/-- A lower-cost reconstruction needs many disjoint pairs, Section 62. -/
theorem cap_matching {P H δ E F q : ℝ}
    (before : E ≤ P*(H-δ)) (after : P*H ≤ F)
    (deletions : F ≤ E+32*(2*q)) : δ*P/64 ≤ q := by linarith

/-- The trial cost and vertical residual enclose the one-atom optimum. -/
theorem cap_residual {D g t η : ℝ}
    (curvature : D + g*t + 7/2*t^2 ≤ η) :
    D-g^2/14 ≤ η := by nlinarith [sq_nonneg (7*t+g)]

end SurfaceBounds

#print axioms SurfaceBounds.cap_clip
#print axioms SurfaceBounds.cap_cross
#print axioms SurfaceBounds.cap_sum
#print axioms SurfaceBounds.cap_dense
#print axioms SurfaceBounds.cap_matching
#print axioms SurfaceBounds.cap_residual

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
