-- SPDX-License-Identifier: CC-BY-4.0
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Scalar steps in Parts III to LII. The geometric and analytic hypotheses are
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

/-- Pressure lower test for two scalar gaps, Section 74. -/
theorem two_gap_test {F Z E p R u v g h t : ℝ}
    (comparison : F+p*(Z-R) + (g+p)*u + (h+p)*v + 39*(u^2+v^2) ≤ t)
    (lower : t ≤ E) :
    F+p*(Z-R) - ((g+p)^2+(h+p)^2)/156 ≤ E := by
  nlinarith [sq_nonneg (78*u+(g+p)), sq_nonneg (78*v+(h+p))]

/-- Comparing the best release of the last gap with the next release. -/
theorem diminishing_gain {oldMin oldTrial oldPinned newMin newPinned : ℝ}
    (admissible : oldMin ≤ oldTrial)
    (stressIntegral : oldPinned-oldTrial > newPinned-newMin) :
    oldPinned-oldMin > newPinned-newMin := by linarith

/-- Summing a pressure inequality on a set of g retained columns, Section 81. -/
theorem retained_columns {P g E L R M p F Z : ℝ}
    (ng : 0 ≤ g) (hp : 0 ≤ p)
    (height : Z ≤ (P-g)*L+g*R)
    (support : M ≤ E+p*(L-R))
    (bulk : P*(E+p*L) ≤ F+p*Z) :
    (P-g)*E+g*M ≤ F := by
  linarith [mul_le_mul_of_nonneg_left height hp,
    mul_le_mul_of_nonneg_left support ng]

/-- Block charges after using the specified length 10^9 N^2.
    m counts marked blocks, u counts unmarked blocks not fitted. -/
theorem translation_faults {N B m u E W : ℝ}
    (size : 1 ≤ N) (holes : 0 ≤ B) (count : 0 ≤ m)
    (marked : m ≤ 40*B)
    (bound : W + 50000*N*u - 20000*N*(u+m) - 400*10^9*N^3*m ≤ E) :
    W - 2*10^13*N^3*B + 30000*N*u ≤ E := by
  have hn : 0 ≤ N := by linarith
  have hc : N ≤ N^3 := by nlinarith [mul_nonneg hn (sq_nonneg (N-1))]
  have hcube : 0 ≤ N^3 := by positivity
  linarith [mul_le_mul_of_nonneg_left marked hcube,
    mul_le_mul_of_nonneg_right hc count, mul_nonneg hcube holes]

/-- Inserting the tilted row and then using the two layer counts. -/
theorem outer_coverage {E C F extra p y u R r W : ℝ}
    (nonneg : 0 ≤ p) (room : r ≤ R-u)
    (empty : W ≤ E)
    (filled : W ≤ E+extra+p*(u+y-R))
    (insertion : C = extra+p*(y-r))
    (before : E+min 0 C ≤ F) :
    W ≤ F := by
  have a : W ≤ E + C := by linarith [mul_le_mul_of_nonneg_left room nonneg]
  have b : W-E ≤ min 0 C := le_min (by linarith) (by linarith)
  linarith

/-- An upper-only interval costs a positive amount per length,
    even when the particle count is unrestricted. -/
theorem high_interval {η m P E : ℝ}
    (gain : η < -0.0013)
    (low : m*η + 0.0002*m ≤ E)
    (dense : P*η + 0.0002*m + 0.14*(m-P) ≤ E) :
    P*η + 0.0002*P ≤ E := by
  rcases le_total m P with h | h
  · linarith [mul_le_mul_of_nonneg_left h
      (show 0 ≤ -η-0.0002 by linarith)]
  · linarith

/-- The concavity comparison of two consecutive horizontal gaps, Section 93.
    The input is the decreasing-slope inequality on shifted intervals. -/
theorem reflected_gap {A B C D : ℝ} (slope : D-B ≤ 2*(C-A)) :
    (2*A-B)+D ≤ 2*C := by linarith

/-- A lower bound on the entire chord permits a floor on its
    single-step term even before summing over the period. -/
theorem odd_chord {S T E guard : ℝ} (jensen : S+T ≤ E)
    (rest : T ≤ 0) (floorBound : guard ≤ E) :
    max S guard+T ≤ E := by
  rcases le_total S guard with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    exact jensen

/-- A cyclic sum of bounds on two consecutive gaps gives
    one copy of the modified potential on every gap. -/
theorem pair_gaps_sum {ι : Type*} (edges : Finset ι) (next : ι → ι)
    (W R : ι → ℝ)
    (pair : ∀ i ∈ edges, R i + R (next i) ≤ 2*W i)
    (cyclic : ∑ i ∈ edges, R (next i) = ∑ i ∈ edges, R i) :
    ∑ i ∈ edges, R i ≤ ∑ i ∈ edges, W i := by
  have h := Finset.sum_le_sum pair
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, cyclic] at h
  linarith

/-- Actual cap cost after transferring the energy comparison back
    from the clamped set in Section 96. -/
theorem cap_clamp {E F U H n : ℝ}
    (count : 0 ≤ n) (before : H+0.005*U ≤ F)
    (retained : 1.73*n ≤ U) (move : F ≤ E + 0.006*n) :
    H+0.002*n ≤ E := by linarith

/-- Coefficients of the two endpoints in the decomposition of a
    chord of odd length. Each interior step has coefficient one. -/
theorem odd_weights (n j : ℝ) :
    n * ((n+1-j)+j) = n*(n+1) ∧
    (n+1)*(j+(n-j)) = n*(n+1) := by
  constructor <;> ring

/-- Counting possible starts to one side of a mixed pair. -/
theorem boundary_price {k S A B : ℝ} (left : A+B = (k-2)*S)
    (symm : A = B) : 2*A = (k-2)*S := by linarith

/-- Two opposite odd projections. The first square is the mean
    displacement and the second is the alternating displacement. -/
theorem alternating_loss (x y z w : ℝ) :
    (x+y+(z-w)/2)^2 + (x+y-(z-w)/2)^2 ≤
      3*x^2+6*y^2+z^2+w^2 := by
  linarith [sq_nonneg (x-2*y), sq_nonneg (z+w)]

/-- Eliminate the two vertical shifts in one step, retaining
    the stronger estimate for a positive excess separation. -/
theorem vertical_remainder {u v b : ℝ} (eq : b = -u-v) (top : 0 ≤ v) :
    -0.87*b^2 ≤ (24*u^2-1.6*v^2)/2 ∧
    (0 ≤ b → 30*b^2 ≤ (60*u^2-1.6*v^2)/2) := by
  have eu : u = -b-v := by linarith
  rw [eu]
  constructor
  · linarith [sq_nonneg (15*b+14*v), sq_nonneg b]
  · intro hb
    linarith [mul_nonneg hb top, sq_nonneg v]

/-- For clipping at a high endpoint, either the low phase or
    a horizontal displacement must contribute. -/
theorem clipped_high {d A w : ℝ} (hd : 0 < d) (hw : 0.07 ≤ A+w) :
    0.6*d < 49*d^2 + 3.6*(A-d)^2 - 2*A^2 + 4*w^2 := by
  have cross := mul_le_mul_of_nonneg_left hw hd.le
  have pos : 0 < d^2 := by positivity
  linarith [sq_nonneg (A - (69/14)*d), sq_nonneg (w - (15/14)*d)]

/-- The comparison term on adjacent steps disappears over a period.
    The loss for long chords has already been charged to each boundary. -/
theorem calibrated_period {ι : Type*} (s : Finset ι) (next : ι → ι)
    (L G B : ι → ℝ) {E : ℝ}
    (pair : ∀ i ∈ s, G (next i) - G i + B i ≤ L i)
    (cyclic : ∑ i ∈ s, G (next i) = ∑ i ∈ s, G i)
    (chords : ∑ i ∈ s, L i ≤ 2*E + ∑ i ∈ s, B i) : 0 ≤ E := by
  have total := Finset.sum_le_sum pair
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, cyclic] at total
  linarith

/-- Bound the correction when the phase on a low endpoint clips.
    A full square in the total width remains available. -/
theorem clipped_low (d A : ℝ) :
    0.6*d < 49*d^2+3.6*(A-d)^2-2*A^2+2*0.07^2 := by
  linarith [sq_nonneg (A - (9/4)*d), sq_nonneg (d - 3/445)]

/-- Three affine lower bounds for the canonical energy imply
    the free minimum and its penalty for excess mass. -/
theorem occupancy_lines {E η ρ P m : ℝ}
    (lower : ρ ≤ η) (neg : η ≤ 0) (period : 0 ≤ P)
    (one : m*η ≤ E)
    (two : P*(2*η-ρ)+m*(ρ-η) ≤ E)
    (many : P*(ρ-0.002)+m*0.001 ≤ E) :
    P*ρ ≤ E ∧ P*ρ+0.001*(m-2*P) ≤ E := by
  constructor
  · rcases le_total m P with h | h
    · linarith [mul_le_mul_of_nonpos_right h neg,
        mul_le_mul_of_nonneg_left lower period]
    rcases le_total m (2*P) with k | k
    · linarith [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr lower)]
    · linarith
  · linarith

/-- Solve the two counting identities at intermediate density. -/
theorem occupancy_sizes {P m s t X Y : ℝ}
    (steps : m = s+t+X) (width : 2*P = 2*s+t+Y) :
    s-(2*P-m) = X-Y ∧ t/2-(m-P) = Y/2-X := by
  constructor <;> linarith

/-- In a fully matched double row, downward edges of the lower row
    reach fixed sites. Edges of the upper row end at lower sites. -/
theorem double_anchor {l h Bₗ Bₕ : ℝ} (nonneg : 0 ≤ Bₕ)
    (low : l ≤ 2*Bₗ) (high : h ≤ 4*Bₕ+8*l) :
    (l+h)/12 ≤ (3/2)*(Bₗ+Bₕ) := by linarith

/-- Section 116. The loss from cutting is proportional to the coarse
    count. The loss from clamping is proportional to the fine count. -/
theorem two_tolerances {E EA EB Eclamp C N F s t M κ c d : ℝ}
    (cut : EA+EB-C ≤ E)
    (clamp : Eclamp-d*F/4 ≤ EA)
    (coarse : c*N ≤ Eclamp) (fine : d*F ≤ Eclamp)
    (splitting : C ≤ c*N/4) (cn : 0 ≤ c*N)
    (anchored : t/12 ≤ EB)
    (cells : s ≤ 2*M*F) (fcount : 0 ≤ F) (rest : 0 ≤ t)
    (hk : 0 ≤ κ) (kfirst : κ*(2*M) ≤ d/4) (ksecond : κ ≤ 1/12) :
    κ*(s+t) ≤ E := by
  have hs : κ*s ≤ d/4*F := by
    calc
      κ*s ≤ κ*(2*M*F) := mul_le_mul_of_nonneg_left cells hk
      _ = κ*(2*M)*F := by ring
      _ ≤ d/4*F := mul_le_mul_of_nonneg_right kfirst fcount
  linarith [mul_le_mul_of_nonneg_right ksecond rest]

/-- Replacing a very low projected value by the true minimum of the
    potential is safe if the opposite term is guarded as in Section 119. -/
theorem guarded_third {u v p q E : ℝ}
    (base : -1 ≤ E) (jensen : u+v ≤ 2*E) (lp : p ≤ E) (lq : q ≤ E) :
    max (-1) (min u (1+2*p)) + max (-1) (min v (1+2*q)) ≤ 2*E := by
  rcases le_total (-1) (min u (1+2*p)) with hu | hu <;>
    rcases le_total (-1) (min v (1+2*q)) with hv | hv
  · rw [max_eq_right hu, max_eq_right hv]
    linarith [min_le_left u (1+2*p), min_le_left v (1+2*q)]
  · rw [max_eq_right hu, max_eq_left hv]
    linarith [min_le_right u (1+2*p)]
  · rw [max_eq_left hu, max_eq_right hv]
    linarith [min_le_right v (1+2*q)]
  · rw [max_eq_left hu, max_eq_left hv]
    linarith

/-- A signed height coefficient requires opposite bounds on the kink. -/
theorem lift_kink {h p H s t : ℝ} (lo : s ≤ H) (hi : H ≤ t) :
    p * max 0 (h-H) ≤ p * max 0 (h-(if 0 ≤ p then s else t)) := by
  split_ifs with hp
  · exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) hp
  · exact mul_le_mul_of_nonpos_left (max_le_max le_rfl (by linarith)) (le_of_not_ge hp)

/-- Uniform upper bound on the contraction response of the two gaps. -/
theorem lift_shifts {x y : ℝ}
    (first : 95*x ≤ 17*(x+0.00014))
    (last : 78*y ≤ 17*(x/4+0.00014/8)) :
    x < 0.000031 ∧ y < 0.000006 := by
  constructor <;> linarith

/-- The difference of the two low field increments is needed here. -/
theorem lift_margin {η ρ η' ρ' u v : ℝ}
    (old : 0.00002175037650 ≤ η-ρ) (single : η+u ≤ η')
    (double : ρ' ≤ ρ+v+0.074*0.00014)
    (drift : v-u ≤ 0.0043*0.00014*17/4) :
    0.000008 < η'-ρ' := by linarith

/-- All three supports on an expanded stack, with the exterior field
    still bounded by the perfect field. Includes both width thresholds. -/
theorem expanded_supports {J η u v D : ℝ} (hJ : J ≤ -1.032811706)
    (field : -0.001304 ≤ η) (single : u ≤ -0.00122)
    (double : -0.001326 ≤ v) (order : v ≤ u) (width : 0.651 ≤ D) :
    let C := if 0.94 ≤ D then (2.0640 : ℝ) else 2.06310
    C ≤ -2*J+2*(η-u) ∧
    C ≤ -2*J+2*(η-(v-u))-(2*u-v)*D ∧
    C ≤ -2*J+2*(η-0.001)-(v-0.002)*D := by
  have hD : 0 ≤ D := by linarith
  have line₂ := mul_le_mul_of_nonneg_right
    (show 2*u-v ≤ -0.00111 by linarith) hD
  have line₃ := mul_le_mul_of_nonneg_right
    (show v-0.002 ≤ -0.00322 by linarith) hD
  dsimp only
  split_ifs <;> constructor <;> first | linarith | constructor <;> linarith

/-- The upward transfer at a common low site, after reserving one
    hundredth of each squared displacement. -/
theorem lifted_low {a w d z B : ℝ} (hz : z = d+w)
    (low : w ≤ 0 → 29.99*w^2-0.81*z^2 ≤ B)
    (high : 0 ≤ w → 11.99*w^2-0.81*z^2 ≤ B) :
    let p := 8*a+0.81*d;
    -3.26*d^2-16*a*d-(max 0 (-p))^2*50/1459-(max 0 p)^2*50/559 ≤
      B-2.45*d^2-16*a*z := by
  subst z
  dsimp only
  rcases le_total w 0 with hw | hw
  · specialize low hw
    rcases le_total (8*a+0.81*d) 0 with hp | hp
    · rw [max_eq_right (neg_nonneg.mpr hp), max_eq_left hp]
      linarith [sq_nonneg (29.18*w-(8*a+0.81*d))]
    · rw [max_eq_left (neg_nonpos.mpr hp), max_eq_right hp]
      linarith [sq_nonneg (29.18*w-(8*a+0.81*d)), sq_nonneg (8*a+0.81*d)]
  · specialize high hw
    rcases le_total (8*a+0.81*d) 0 with hp | hp
    · rw [max_eq_right (neg_nonneg.mpr hp), max_eq_left hp]
      linarith [mul_nonpos_of_nonpos_of_nonneg hp hw, sq_nonneg w, sq_nonneg (8*a+0.81*d)]
    · rw [max_eq_left (neg_nonpos.mpr hp), max_eq_right hp]
      linarith [sq_nonneg (11.18*w-(8*a+0.81*d))]

/-- The second normalized test controls the cost at a common high site. -/
theorem lifted_high {a d z B N : ℝ}
    (field : 11.99*(z-d)^2-0.81*z^2 ≤ B)
    (normalized : a^2 ≤ N+8.49*d^2-(11.99*d+4*a)^2*50/409) :
    a^2+8*a*z+3*z^2 ≤ N+B-3.5*d^2 := by
  linarith [sq_nonneg (8.18*z-11.99*d-4*a)]

/-- The two transfers at one high atom use the same displacement. -/
theorem common_high (d z : ℝ) :
    (if d ≤ 0 then (10:ℝ) else 31)*d^2 ≤
      34*d^2+6*z^2+(8*z+16*max 0 z)*d := by
  split_ifs with hd
  · rcases le_total 0 z with hz | hz
    · rw [max_eq_right hz]
      linarith [sq_nonneg (z+2*d)]
    · rw [max_eq_left hz]
      linarith [sq_nonneg (3*z+2*d), sq_nonneg d]
  · rcases le_total 0 z with hz | hz
    · rw [max_eq_right hz]
      linarith [sq_nonneg z, sq_nonneg d, mul_nonneg hz (le_of_not_ge hd)]
    · rw [max_eq_left hz]
      linarith [sq_nonneg (3*z+2*d), sq_nonneg d]

/-- The phase retained on a common low atom is enough at clipping. -/
theorem lift_clip {d A w : ℝ} (hd : 0 ≤ d) (hw : 0.07 ≤ A+w) :
    0.60*d ≤ 49*d^2+3.6*(A-d)^2-2*A^2+3.98*w^2 := by
  have cross := mul_le_mul_of_nonneg_left hw hd
  linarith [sq_nonneg (A-(69/14)*d), sq_nonneg (w-(1500/1393)*d), sq_nonneg d]

/-- From the bounded multiplicity of the charges to Theorem W. -/
theorem lift_cells {E S A : ℝ} (cost : A ≤ 2*E)
    (nonneg : 0 ≤ A) (charge : S ≤ 400000*A) :
    (1/1000000)*S ≤ E := by linarith

/-- The two tolerances still pay for cutting after freezing in finite
    windows. B is a possible separately charged error at failed tests. -/
theorem mobile_patch {Δ E C D B N F : ℝ}
    (frozen : (N+F)/2-D ≤ E) (change : E-C-B ≤ Δ)
    (natural : C ≤ N/4) (artificial : D ≤ F/4) (fine : 0 ≤ F) :
    N/4-B ≤ Δ := by linarith

/-- Comparing a strip with holes to the completed solid. Distances
    from the repaired sites restrict the deleted cap count. -/
theorem open_cap_cost {E R N N' m a r c B : ℝ}
    (hc : 0 ≤ c) (small : c ≤ 0.1)
    (positive : 0 ≤ r) (pack : r ≤ 5*m)
    (loss : R ≤ E+32*(a+r)+4*m)
    (change : N ≤ N'+r) (solid : c*N'-B ≤ R) :
    c*N-B-165*m-32*a ≤ E := by
  linarith [mul_le_mul_of_nonneg_left change hc,
    mul_le_mul_of_nonneg_right small positive]

/-- Squared-length coordinates in the triangular frame, Section 139. -/
theorem metric_weights (x y b : ℝ) (hb : b^2 = 3/4) :
    (x^2-y^2/3)^2 + (2*y^2/3+4*b*x*y/3)^2 +
      (2*y^2/3-4*b*x*y/3)^2 = (x^2+y^2)^2 := by
  linarith only [congrArg (fun v : ℝ => v*x^2*y^2) hb]

/-- y represents b times the off-diagonal entry of the symmetric form. -/
theorem metric_triangle_norm (x y z : ℝ) :
    x^2+(x/4+y+3*z/4)^2+(x/4-y+3*z/4)^2 =
    3*((x+z)^2+2*(x^2+8*y^2/3+z^2))/8 := by ring

/-- The loss from replacing the exact change m - v/2 by its mean. -/
theorem metric_variance {m v : ℝ}
    (low : -(0.013+0.013^2/2) ≤ m) (pos : 0 ≤ v) (top : v ≤ 0.013^2) :
    112*(m-v/2)^2+12.74*v ≤ 112*m^2+14.3*v := by
  linarith [mul_le_mul_of_nonneg_right low pos, mul_le_mul_of_nonneg_right top pos]

/-- The coefficient left on the two unshared directions. -/
theorem metric_jump (a b c d : ℝ) :
    (4/3)*((a-b)-(c-d))^2+(4/9)*((a-b)+(c-d))^2 ≤
      (16/3)*(a^2+b^2+c^2+d^2) := by
  linarith only [sq_nonneg (a+b), sq_nonneg (c+d), sq_nonneg (a-b+c-d)]

/-- Slabwise linear chord coefficient, with k = S / b_i, y = b_i E12
    and z = b_i^2 E22. -/
theorem metric_stress (h k x y z : ℝ) :
    (h^2-k^2/4)*x + (k^2/2+h*k)*(x/4+y+z) +
      (k^2/2-h*k)*(x/4-y+z) = h^2*x+2*h*k*y+k^2*z := by ring

/-- Four angles in the trace estimate, including the middle weight twice. -/
theorem metric_trace (a b c : ℝ) :
    (1.5*(a+2*b+c))^2 ≤ 9*(a^2+2*b^2+c^2) := by
  linarith only [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]

/-- A missing outgoing step has a reserve even at a tilted period. -/
theorem metric_omission {C D flux V U L : ℝ}
    (count : C-D = flux) (covered : L ≤ -U) :
    -V*flux/2 + (U-V) + L ≤ -V*(C+D)/2 + V*(D-1) := by
  linarith only [congrArg (fun v : ℝ => v*V) count, covered]

/-- Doubled errors in the strip proof, Section 150. -/
theorem metric_bound {E H M N B : ℝ}
    (hm : 0 ≤ M) (hn : 0 ≤ N) (hb : 0 ≤ B)
    (cost : 2*(E-H-0.498*M-0.996*N+0.020*(M+N)) ≥
      (75-112*0.191-14.3*2.07-54*0.285)*B -
      (0.00075*(112*0.413+14.3*13.5)+0.248+0.057+0.085)*(M+N)) :
    E ≥ H+0.19*M+0.69*N+3.5*B := by linarith

/-- Progress towards the second atom after a step in a nearest direction. -/
theorem metric_shortening {d b : ℝ} (hd : 2 ≤ d) (hb : 0.866 ≤ b) :
    d^2+1-2*b*d < (d-0.75-0.0047)^2 := by
  linarith [mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ d)]

/-- The two scalar products of a lattice point with e-f and f. -/
theorem metric_sector {j k : ℤ} (ha : -1 < j-k) (hb : -1 < j+2*k)
    (nz : j ≠ 0 ∨ k ≠ 0) : 1 ≤ j ∧ 1 ≤ j+k := by omega

/-- Removing the nearest unit step decreases the triangular graph distance. -/
theorem metric_count {j k : ℤ} (ha : 1 ≤ j) (hb : 1 ≤ j+k) :
    max (max |j-1| |k|) |j-1+k| + 1 = max (max |j| |k|) |j+k| := by
  simp only [abs_eq_max_neg]
  omega

/-- Quantitative obstruction from a disjoint family of failed tests. -/
theorem metric_failure {E H ε P m : ℝ}
    (deletion : H-64*m ≤ E) (gain : E ≤ H-ε*P) :
    ε*P/64 ≤ m := by linarith

/-- Face-count and interaction estimates for the detached set. -/
theorem detached_budget {Δ I sides isolated : ℝ}
    (edges : 0 ≤ sides) (sites : 0 ≤ isolated)
    (budget : 0.445*(11/14*sides+3*isolated) ≤ Δ)
    (attraction : -I ≤ 0.269*sides+0.182*isolated) :
    Δ/5 ≤ Δ+I := by linarith

/-- Arbitrary deletions may disconnect whole regions from the deep solid. -/
theorem detached_cut {E X H s Y : ℝ} (detached : 0 ≤ Y)
    (cut : X+Y/5 ≤ E+32*s) (tested : H ≤ X) : H-32*s ≤ E := by linarith

/-- Self images occur twice in U and once in the removal cost. -/
theorem film_delete {U J e : ℝ} (comparison : U-J-e ≤ 0) (images : J < 0) :
    U ≤ e+J ∧ U < e := by constructor <;> linarith

theorem film_wall {U β : ℝ} (scale : 25 < β)
    (packing : β^2-118/5*β ≤ U) : 1 < U := by
  linarith [sq_nonneg (β-25)]

/-- For q = r^(-2), radial plus tangential second derivatives. -/
theorem film_trace (a q : ℝ) :
    (156*a^2*q^7-84*a*q^4) + 12*a*q^4*(1-a*q^3) =
    72*a*q^4*(2*a*q^3-1) := by ring

/-- A cut with exact lower and upper half crystals of zero combined excess. -/
theorem film_cut {u v a b i j k l : ℝ} (bulk : a+b+l = 0) :
    (u+v+i) - (u+b+j) - (a+v+k) = i-j-k+l := by linarith

theorem film_endpoint {ci cj g E : ℝ} (glue : ci ≤ cj+g)
    (split : E+g ≤ ci) (tail : cj ≤ E) : ci = cj+g ∧ E = cj := by
  constructor <;> linarith

theorem film_orientation {ci cj g d : ℝ} (split : ci = cj+g)
    (gap : d ≤ g) (hd : 0 < d) : cj < ci := by linarith

/-- The norm on a triangular lattice is even only on the even sublattice. -/
theorem film_parity {j k : ℤ} (even : (j^2+j*k+k^2)%2 = 0) :
    j%2 = 0 ∧ k%2 = 0 := by
  let a := j/2
  let b := k/2
  have hj : j = 2*a ∨ j = 2*a+1 := by unfold a; omega
  have hk : k = 2*b ∨ k = 2*b+1 := by unfold b; omega
  rcases hj with h|h <;> rcases hk with q|q <;> rw [h,q] at even ⊢ <;>
    simp [pow_two, Int.add_emod, Int.mul_emod] at even ⊢

/-- The area comparison only needs a lower triangle count. -/
theorem film_area {q n D b R A : ℝ} (hb : 0 ≤ b) (faces : 2*(n-500*D) ≤ q)
    (area : b/2*q-R ≤ A) : b*n ≤ A+500*b*D+R := by
  linarith only [area, mul_le_mul_of_nonneg_left faces hb]

/-- The film and bare force kernels differ by the far endpoint. -/
theorem film_work (f x y : ℝ) : -f*x+5*f*((x-y)/5) = -f*y := by ring

/-- Square completion for the optimal derivative in physical units. -/
theorem film_derivative {f A C : ℝ} (h : f = 12*A*C) (x v : ℝ) :
    f/4*x*v-A/2*v^2 = 9/2*A*C^2*x^2-A/2*(v-3*C*x)^2 := by rw [h]; ring

theorem film_integral (A C : ℝ) :
    12*A*C^2*(1/4-1/7)-9*A*C^2/14 = 9*A*C^2/14 := by ring

theorem film_saturation {K J q c : ℝ} (h : J+c*q ≤ K) (hc : 0 < c) :
    q ≤ (K-J)/c := by
  apply (le_div_iff₀ hc).2
  linarith

/-- After scaling by x^7 the excess over the optimal budget has this factor. -/
theorem film_penalty (x : ℝ) :
    1+7*x^8-8*x^7 = (x-1)^2*(7*x^6+6*x^5+5*x^4+4*x^3+3*x^2+2*x+1) := by ring

theorem film_penalty_strict {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) :
    8*x^7 < 1+7*x^8 := by
  apply sub_pos.mp
  rw [film_penalty]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)

theorem end_force {r a b : ℝ} (unit : 1.058 < r)
    (near : a < 0.845) (far : b < 0.201) : 1.155*0.01 < r-a-b := by linarith

/-- Directions e, f, g, -e, -f, -g in cyclic order.
    A high end with at least three neighbours yields either a force pair
    after reflection, or the neighbouring directions needed for insertion. -/
theorem end_cases (e f g l d r : Bool)
    (missing : !(e && l) = true) (upper : f = g)
    (many : 3 ≤ e.toNat + f.toNat + g.toNat + l.toNat + d.toNat + r.toNat) :
    (e && f && !l && !d) = true ∨ (e && r && !l && !g) = true ∨
    (l && g && !e && !r) = true ∨ (l && d && !e && !f) = true ∨
    (f && g && ((!l && d) || (!e && r))) = true := by
  cases e <;> cases f <;> cases g <;> cases l <;> cases d <;> cases r <;>
    simp_all [Bool.toNat]

theorem end_move :
    (3:ℝ)*10^(-9:ℤ) < 0.01*10^(-6:ℤ)-4500*10^(-12:ℤ) := by norm_num

theorem end_count {n d f a E : ℝ} (split : n = d+f+a)
    (deletion : 0.18*d ≤ E) (force : 0.0000000055*f ≤ E)
    (insertion : 0.5*a/30 ≤ E) (h : 0 ≤ E) : 0.000000001*n ≤ E := by linarith

theorem end_cut : (0.000000001 : ℝ) < 1/(400*5^8) := by norm_num

/-- Number of steps on a shortest path in a sector of angle 60 degrees. -/
theorem tube_steps (m n : ℝ) :
    3*(m+n)^2 ≤ 4*(m^2+m*n+n^2) := by
  linarith only [sq_nonneg (m-n)]

theorem tube_transport (j k : ℝ) :
    (|j|+k)^2 ≤ 4*(j^2+j*k+k^2) := by
  rcases le_total 0 j with h|h
  · rw [abs_of_nonneg h]
    linarith only [sq_nonneg (j-k), sq_nonneg (j+k)]
  · rw [abs_of_nonpos h]
    linarith only [sq_nonneg (j+k)]

/-- Comparison of two lifted endpoints with an extra last edge. -/
theorem tube_labels {r : ℝ} (hr : r ≤ 53) :
    (2*0.0055+0.0064)*r+0.0055 < 1-0.0055 := by linarith

/-- In the clamped prefix construction the only active constraints apart
    from 0 and h are the two endpoint counts. -/
theorem tube_clamp {i m n x h : ℝ} (lo : 0 ≤ i) (hi : i ≤ h)
    (hlo : h-n-2/3 ≤ x) (hhi : x ≤ m+2/3)
    (rounding : |i-x| ≤ 1/2) (hn : 0 ≤ n) (hm : 0 ≤ m) (total : h ≤ m+n) :
    |max (max 0 (h-n)) (min (min h m) i) - x| ≤ 2/3 := by
  rw [abs_le] at rounding ⊢
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem tube_width {r d : ℝ} (hr : 0 ≤ r) (fit : (1-1.155*0.0055)*r ≤ d) :
    1+2*1.155*0.0055*r ≤ 1+0.0128*d := by linarith

theorem tube_disk {s : ℝ} :
    1+0.0128*(s+0.9945)+0.9945/2 < 1.52+0.0128*s := by linarith

theorem tube_area (u v s p : ℝ) :
    2*s*(u+v*s)+p*(u+v*s)^2 =
      (2*v+p*v^2)*s^2 + (2*u+2*p*u*v)*s + p*u^2 := by ring

theorem tube_short {E H M N B : ℝ} (hm : 0 ≤ M) (hn : 0 ≤ N) (hb : 0 ≤ B)
    (cost : 2*(E-H-0.498*M-0.996*N+0.020*(M+N)) ≥
      (75-112*0.191-14.3*2.07-54*0.285)*B -
      (0.4844795+0.0524)*(M+N)-0.399*M-0.676*N) :
    E ≥ H+0.010*M+0.36*N+3.5*B := by linarith

theorem tube_facet {E H M N B : ℝ} (hm : 0 ≤ M) (hn : 0 ≤ N) (hb : 0 ≤ B)
    (cost : 2*(E-H-0.498*M-0.996*N+0.020*(M+N)) ≥
      (75-112*0.191-14.3*2.07-54*0.285)*B -
      (0.4844795+0.0524)*(M+N)-0.0361*M-0.065*N) :
    E ≥ H+0.19*M+0.67*N+3.5*B := by linarith

theorem tube_terminal : (2:ℝ)*(1+10.02/0.855)^2 < 324 := by norm_num

/-- The polynomial used to bound the squared chord across two arcs. -/
theorem arc_mono {q t : ℝ} (h : 0 ≤ q) (ht : q ≤ t) (top : t ≤ 1) :
    q^2-q^4/12+q^6/360 ≤ t^2-t^4/12+t^6/360 := by
  have hr := pow_le_pow_left₀ h ht 2
  have hx : t^2 + q^2 ≤ 2 := by
    linarith [pow_le_pow_left₀ (h.trans ht) top 2]
  linarith only [hr, pow_le_pow_left₀ h ht 6,
    mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hx)]

theorem arc_removal {p q r b : ℝ}
    (inner : p ≤ 7.30) (outer : q ≤ 1.45) (tail : r < 0.59)
    (bulk : 3.36 < b) : p+q+r-b < 6 := by linarith

theorem arc_failure {E H ε P m : ℝ}
    (deletion : H-12*m ≤ E) (gain : E ≤ H-ε*P) :
    ε*P/12 ≤ m := by linarith

theorem arc_gap_count {δ m g : ℝ}
    (failed : δ/12 ≤ m) (transport : m ≤ 324*g) : δ/3888 ≤ g := by linarith

/-- The three-height obstruction when a half-turn could put other
    orbits too close. Here h and k are the depths of sites two and three. -/
theorem cyl_heights {h k : ℝ} (order : h ≤ k) (span : 0.635 < k)
    (overlap : 2*k-h ≤ 0.90) : 0.37 < h ∧ h ≤ 0.90 ∧ k ≤ (0.90+h)/2 := by
  constructor
  · linarith
  constructor <;> linarith

theorem cyl_delete {U μ : ℝ} (cost : 3.3486 < μ) (upper : U < 3.30) :
    0.0001 < μ-U := by linarith

/-- Two copies of the surface share the seam and gain the cross attraction. -/
theorem cyl_mirror {E F C Y μ : ℝ} (near : E ≤ 2*1.2888727121+0.0001)
    (seam : 3.3486 < μ) (identity : Y = 2*E-(2*μ-F)-C) :
    Y + C < F - 1.541 := by linarith

theorem cyl_deficit {Y F C : ℝ} (budget : Y+C < F-1.541)
    (bound : F ≤ 2.007) (cross : 0.017+2*0.0028 ≤ C) :
    Y < 0.445 := by linarith

theorem cyl_angles :
    (5:ℝ)*0.467*(2*0.35^2+0.24^2) < (3.1415/3)^2 := by norm_num

theorem cyl_flat {E H μ F F₀ I I₀ W : ℝ}
    (surf : E ≤ 2*(H-0.001326)+0.0001)
    (upper : W ≤ 2*E-2*μ+F+I) (flat : 0 = 4*H-2*μ+F₀+I₀)
    (h : F ≤ 2.007) (h₀ : 1.998 < F₀) : W < 0.004+I-I₀ := by linarith

/-- Diagonal and horizontal coefficients of the pulled-back metric. -/
theorem cyl_chord (b s k x y z : ℝ) :
    (s^2-k^2/4)*x + (k^2/2+s*k)*(x/4+b*y+b^2*z) +
    (k^2/2-s*k)*(x/4-b*y+b^2*z) =
    s^2*x+2*s*k*b*y+k^2*b^2*z := by ring

theorem cyl_weights :
    (8:ℝ)*0.166*0.192+(4*0.019)^2 < 0.52^2 := by norm_num

theorem cyl_first_boot {x : ℝ} (h : x^2 < 0.004+0.52*0.591*x) :
    x^2 < 0.104 := by
  linarith only [h, sq_nonneg (x-0.32)]

theorem cyl_second_boot {x : ℝ} (h : x^2 < 0.004+0.52*0.457*x) :
    x^2 < 0.066 := by
  linarith only [h, sq_nonneg (x-0.254)]

/-- Scalar components of the two diagonal modes in a single slab. -/
theorem cyl_modes {b : ℝ} (hb : b^2 = 3/4) (x y u v : ℝ) :
    ((u-x)/2+b*(v-y))^2/2 + (-(u+x)/2+b*(v+y))^2/2 =
    (x^2+u^2)/4+3*(y^2+v^2)/4-b*(x*v+y*u) := by
  rw [show 3*(y^2+v^2)/4 = b^2*(y^2+v^2) by rw [hb]; ring]
  ring

theorem cyl_neighbors {b : ℝ} (hb : b^2 = 3/4) (x y : ℝ) :
    b*x*y ≤ 3*x^2/4+y^2/4 := by
  linarith only [sq_nonneg (b*x-y/2), congrArg (fun z : ℝ => z*x^2) hb]

theorem cyl_row {x y : ℝ} (d : ℝ) (hd : d = 1 ∨ d = 2) :
    (2+d)*(x^2+y^2) ≤ 6*((2-d/2)*x^2+d/2*y^2) := by
  rcases hd with rfl|rfl <;> linarith only [sq_nonneg x, sq_nonneg y]

theorem cyl_full (x y : ℝ) :
    4*(x^2+y^2) = 4*((2-2/2)*x^2+2/2*y^2) := by ring

theorem cyl_peak (p x y : ℝ) :
    (p+x/2+y/2)^2 ≤ 3/8*(4*p^2+4*x^2+4*y^2) := by
  linarith only [sq_nonneg (p/2-x), sq_nonneg (p/2-y), sq_nonneg (x-y)]

theorem cyl_small_root {d : ℝ} (coarse : d < 0.9) (h : d*(1-d) < 0.09) :
    d < 0.10 := by
  by_contra! hd
  linarith only [h, mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr coarse.le)]

theorem cyl_mean {A B : ℝ} (korn : A ≤ 6*B) (near : 5/2*B ≤ 0.0001) :
    A < 0.016^2 ∧ B < 3*0.004^2 := by constructor <;> linarith

theorem cyl_flatten :
    (16:ℝ) < 40*(1-0.016*2.45)^2-12-101/0.99^8*0.188/3*(1+0.011*2.45)^2 := by
  norm_num

theorem cyl_window {E T H b m : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ m)
    (trial : H ≤ T) (matching : T-E ≤ (11000000*b+2*1000000*m)/2) :
    H-20000000*(b+0.1*m) ≤ E := by linarith

/-- A simultaneous orbit move from the closest pair.
    The curvature is a bound in the scaled direction x-y. -/
theorem cyl_move {b U slope change : ℝ} (hb : 2.7157 ≤ b)
    (bound : b*(1.72*b-5.8656)+0.06*slope ≤ U)
    (stay : U ≤ -3.36+0.0001)
    (upper : change ≤ 0.0001*slope + 6*0.0001^2*(156*b^2+84*b)) :
    change < -0.0001 := by
  linarith only [hb, bound, stay, upper, sq_nonneg (b-2.7157)]


/-- The saving per length forces missed translations, regardless of
    proximity to a minimizing strip. -/
theorem cyl_incidence {a F B C gap D : ℝ} (ha : 0 ≤ a) (hf : 0 ≤ F)
    (h : a*F-C*B ≤ D) (low : D ≤ -gap) : gap ≤ C*B := by
  linarith only [h, low, mul_nonneg ha hf]

/-- After discarding two eighths and allowing a quarter of the remaining
    estimate for reverse translation failures, at least half is left. -/
theorem cyl_centres {m i j k b r : ℝ} (p : i ≤ m/8) (q : j ≤ m/8)
    (s : k ≤ m/4 + b) (cover : m ≤ i+j+k+r) : m/2-b ≤ r := by
  linarith

/-- Updating the lower bound using changes in disjoint rectangles. -/
theorem cyl_rectangles {X Y F G B M a K C q J w : ℝ}
    (ha : a ≤ 0) (hk : -K ≤ a) (hc : 0 ≤ C) (hcost : 0 ≤ J*q)
    (after : a*G-C*M ≤ Y) (saving : Y ≤ X-w*q)
    (pairs : G ≤ F+J*q) (miss : M ≤ B+J*q) :
    a*F-C*B+(w-(K+C)*J)*q ≤ X := by
  linarith only [after, saving, mul_le_mul_of_nonpos_left pairs ha,
    mul_le_mul_of_nonneg_left miss hc, mul_le_mul_of_nonneg_right hk hcost]

theorem cyl_reserve {X W G w q : ℝ}
    (h : W+(w-G)*q ≤ X) (enough : G ≤ w/2) (count : 0 ≤ q) :
    W+w*q/2 ≤ X := by
  linarith only [h, mul_le_mul_of_nonneg_right enough count]

theorem cyl_increment {X F B a C r A v L q : ℝ}
    (ha : 0 < A) (hv : 0 ≤ v)
    (h : a*F-C*B+v*L*q/2 ≤ X) (count : F/2-r*B ≤ A*L*q) :
    (a+v/(4*A))*F-(C+v*r/(2*A))*B ≤ X := by
  have hp := mul_le_mul_of_nonneg_left count hv
  have hb := mul_le_mul_of_nonneg_left h ha.le
  field_simp
  linarith only [hp, hb]

/-- Low frequencies of the boundary determinant, after rescaling. -/
theorem intrinsic_low {X Z c : ℝ} (order : Z ≤ X) (hz : 0 ≤ Z)
    (hc : 0 < c) (edge : 1/3 ≤ c*Z) :
    0 ≤ X^2-Z^2+c*X-1/3 := by
  linarith only [edge, mul_le_mul_of_nonneg_left order hc.le,
    mul_nonneg (sub_nonneg.mpr order) (show 0 ≤ X+Z by linarith)]

theorem intrinsic_aliases {v : ℝ} (hv : 0 ≤ v) (small : v ≤ 1/9) :
    1+11*v/6 ≤ (1-5*v/2)*(1+6*v) := by
  linarith only [mul_nonneg hv (sub_nonneg.mpr small)]

theorem intrinsic_high {X Z v : ℝ} (hv : 0 ≤ v)
    (hx : 0.257*(1+11*v/6) ≤ X) (hz : Z^2 ≤ 3*v/4) :
    0 < X^2-Z^2+1.154*X-1/3 := by
  have hp : 0 ≤ X+0.257*(1+11*v/6) := by linarith
  linarith only [hv, hx, hz, mul_nonneg (sub_nonneg.mpr hx) hp, sq_nonneg v]

theorem intrinsic_bonds :
    (2:ℝ) < 27.9*(1-0.078*2.614)^2-0.78*6.83-
      155*(0.188/3)*(1+0.006*2.614)^2 := by norm_num

/-- The sum of the two squared cross lengths controls the extrapolation. -/
theorem intrinsic_push {e d D W : ℝ} (h : D ≤ 1+e)
    (cross : (1-e)*(1+d)-D-(1+e)*d ≤ W) :
    1-(3+4*d)*e ≤ D+2*W := by linarith

theorem intrinsic_descent :
    (0.65:ℝ) < (1-3.5*0.0335)/1.0167-1.415*0.1533 := by norm_num

/-- Secant of the attractive part, with x,y inverse squared lengths. -/
theorem intrinsic_secant (x y : ℝ) :
    y^3-x^3 = (y-x)*(y^2+y*x+x^2) := by ring

theorem intrinsic_jumps :
    ((2.31:ℝ)+0.014*1.64)^2 < 5.72*0.953 := by norm_num

theorem intrinsic_trace :
    (0.57:ℝ)*(0.51*(1+4*1.51^2)+0.28*16*1.51^2+4*1.51*1.84) < 15.1 := by
  norm_num

theorem intrinsic_metric {E B M V H : ℝ} (hb : 0 ≤ B)
    (cost : 69*B-130*M-V-H ≤ 2*E)
    (mean : M ≤ 0.073*B) (variance : V ≤ 36*B) (trace : H ≤ 15.1*B) :
    4*B ≤ E := by linarith

/-- Signed combinatorial curvature on the capped cylinder. -/
theorem intrinsic_euler {v e t h d a : ℝ} (edges : d = 2*e)
    (angles : a = 3*t) (faces : v-e+t = -h) :
    6*v-3*d+2*a = -6*h := by linarith

theorem intrinsic_turns {x n : ℝ} (small : n ≤ 17) (few : x ≤ 5) :
    (63.26-0.96)*x+4.026*(n-x) < 360 := by linarith

theorem intrinsic_two_inserts :
    (6.81:ℝ) < 2*(0.985+0.999+0.803+0.059+0.065+0.030+0.055)+0.859 := by
  norm_num

theorem intrinsic_blocks {n a b : ℕ} (part : a+b ≤ n)
    (gap : 3 ≤ a) (run : 3 ≤ b) : 6 ≤ n := by omega

/-- Disk mean after subtracting a shorter ranged positive kernel. -/
theorem intrinsic_disk {f g h m : ℝ} (hg : 0 ≤ g)
    (lap : 48-80*0.94/(2.63-0.4979)^2 ≤ h)
    (avg : f-0.94*g+0.4979^2/8*h*g ≤ m) : f ≤ m := by
  linarith only [avg, hg, mul_le_mul_of_nonneg_right lap hg]

theorem intrinsic_fan :
    (0.102:ℝ)+2*(0.229+0.0088+0.0519+0.003+0.0174)+0.127 < 0.859-0.009 := by
  norm_num

theorem intrinsic_force {x : ℝ}
    (taylor : x ≤ -0.009*0.000001+4500*0.000001^2) :
    x < -0.000000001 := by linarith

theorem intrinsic_apex :
    (3.41:ℝ) < 2*0.999+0.973+0.215+2*0.065+0.053+2*0.028 := by norm_num

/-- Horizontal and vertical increments in the summable cut tail. -/
theorem intrinsic_radius {h x n : ℝ} (hn : 0 ≤ n)
    (coords : n ≤ h/0.56+x/0.98) : (0.48*n)^2 ≤ h^2+x^2 := by
  have hs : n^2 ≤ (h/0.56+x/0.98)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr coords)
      (show 0 ≤ h/0.56+x/0.98+n by linarith)]
  have step : n^2 ≤ (1/0.56^2+1/0.98^2)*(h^2+x^2) := by
    calc
      n^2 ≤ (h/0.56+x/0.98)^2 := hs
      _ ≤ (h/0.56+x/0.98)^2 + (x/0.56-h/0.98)^2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = _ := by ring
  have c : (1/0.56^2+1/0.98^2:ℝ) ≤ 1/0.48^2 := by norm_num
  have d := step.trans (mul_le_mul_of_nonneg_right c (add_nonneg (sq_nonneg h) (sq_nonneg x)))
  rw [mul_pow]
  linarith only [d]

theorem intrinsic_walk {t : ℝ} (turn : t ≤ 121.31+3*62.62) : t < 360 := by
  linarith

theorem intrinsic_index {d : ℤ} (bound : 800 ≤ 101*d) : 8 ≤ d := by omega

theorem intrinsic_cut {D A X : ℝ} (cost : 8*0.445 ≤ D)
    (apex : A ≤ 1+0.67) (rows : X ≤ 1.82) :
    0.06 < D-A-X := by linarith

/-- One representative of every opposite pair points into the half-plane. -/
theorem intrinsic_outgoing {L a : ℝ} (bulk : L ≤ 3.4) (unit : a ≤ 0.9963) :
    L-0.077 < 3*0.9838+0.905*(L-3*a) := by linarith

theorem intrinsic_vacancy {L m N E A B : ℝ} (hm : 0 ≤ m)
    (outgoing : L-0.077 ≤ A)
    (cut : B+(A-L)*m+0.9838*N ≤ E) :
    B+0.9838*N-0.077*m ≤ E := by
  linarith only [cut, mul_le_mul_of_nonneg_right outgoing hm]

theorem intrinsic_runs {m N : ℝ} (hm : 0 < m)
    (entrances : m/12 ≤ N ∨ 2*m/25 ≤ N ∨ 3*m/38 ≤ N) :
    0.077*m < 0.9838*N := by
  rcases entrances with h | h | h <;> linarith

theorem intrinsic_exceptions {s m N B d E : ℝ}
    (actual : E ≤ -d) (bound : 4*B+0.9838*N-0.077*m-6*s ≤ E) :
    d+0.9838*N+4*B ≤ 6*s+0.077*m := by linarith

/-- Extrapolate the first step at ratio four. -/
theorem holes_quarter {e D W : ℝ} (h : D ≤ 1+e)
    (hc : (1-e)*(1+9/16)-D-(1+e)*(9/16) ≤ W) :
    1-19*e/6 ≤ D+4*W/3 := by linarith

theorem holes_bar :
    (0.79:ℝ) < (1-19*0.0335/6)/1.0167-2*0.131/3 := by norm_num

theorem holes_vertical {u v : ℝ} :
    (u+v)^2-4*u*v=(u-v)^2 := by ring

/-- Decompose the length difference before summing over the chains. -/
theorem holes_project_length {c d r s v z : ℝ}
    (h : z = c*(r-s*v)) :
    (r-1)*c-(s-1)*d = z-c*s*(1-v)+(s-1)*(c-d) := by
  rw [h]
  ring

/-- Tangent projection and its bounded primitive, with signed height h. -/
theorem holes_primitive {c s d t p q h : ℝ} (unit : c^2+s^2=1) :
    c*(1/2+p)-d*(1/2+q)+(d-c*(c*d+s*t))/2+c*h*(c*t-s*d) =
    (c*p-h*s)-(d*q-h*t)+(c/2+h*s)*(1-(c*d+s*t)) := by
  linarith only [congrArg (fun x : ℝ => h*t*x) unit]

theorem holes_projection_norm {c s d t : ℝ} (first : c^2+s^2=1)
    (second : d^2+t^2=1) :
    (c^2-d^2)^2+(c*s-d*t)^2=(c*t-s*d)^2 := by
  have h : c^2+s^2=d^2+t^2 := by rw [first,second]
  linarith only [congrArg (fun x : ℝ => (c^2-d^2)*x) h]

theorem holes_defect (c r : ℝ) :
    (r-1)*c-(r*c-1)=1-c := by ring

theorem holes_recover {a d c : ℝ} (h : a-d=1-c) (hc : c ≤ 1) :
    0 ≤ a-d := by linarith

theorem holes_triple {m n s a b r : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hs : n ≤ s) (hp : 2*r ≤ a+b) (hb : r ≤ b) :
    r*(n+s) ≤ a*n+b*s+m := by
  linarith only [hm, mul_le_mul_of_nonneg_right hp hn,
    mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hs)]

theorem holes_mesh {B M N O : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hN : 0 ≤ N) (hO : N ≤ O) :
    14*B+0.20*M+0.74*(N+O) ≤
    (70-19.031-26.606-9.216)*B+(0.9838-0.02-0.478-0.076-0.142-0.061)*M+
    (1.9676-0.04-2.110-0.156-0.090-0.043)*N+1.9676*O := by linarith

theorem holes_narrow {B M N O : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hN : 0 ≤ N) (hO : N ≤ O) :
    14*B+0.10*M+0.20*(N+O) ≤
    (70-19.031-26.606-9.216)*B+(0.996-0.02-0.499-0.076-0.050-0.019)*M+
    (1.992-0.04-2.126-0.156-0.050-0.019)*N+1.992*O-
    1.989*(0.107*M+0.326*N+0.271*O) := by linarith

theorem holes_wide {B M N O : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hN : 0 ≤ N) (hO : N ≤ O) :
    7*B+0.02*M+0.28*(N+O) ≤
    (70-21.878-29.161-11.060)*B+(0.996-0.02-0.561-0.153-0.059-0.039)*M+
    (1.992-0.04-2.216-0.276-0.059-0.039)*N+1.992*O-
    1.317*(0.107*M+0.326*N+0.271*O) := by linarith

theorem holes_saving {E P h d s Y X : ℝ}
    (deleted : Y ≤ E+6*s) (bound : P*h+X ≤ Y+d) :
    P*h-E+X ≤ d+6*s := by linarith

/-- In a flat nominal triangle use x = |F q|^2, d = |F q - q|^2.
The ideal squared direction is one. -/
theorem holes_segment {x d t e f z : ℝ}
    (norm : 1-2*t-0.0116 ≤ x) (diff : d ≤ 2*(e+2*f+0.000044))
    (pol : 2*z = x+1-d) :
    0.9655-z ≤ 10*t^2+e+2*f := by
  linarith only [norm,diff,pol,sq_nonneg (t-0.05)]

theorem holes_disks :
    (2:ℝ)+2*0.65 < 2*1.72*0.9655 ∧ (3:ℝ)*0.866 > 2.5+2/4096 := by norm_num

theorem holes_shell {B M N O : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hN : 0 ≤ N) (hO : 0 ≤ O) :
    (450*50*(M+N+O)+500*450*N+336*1130*N)*4/(3*4096^2)+
    (500*(1320*B+250*M)+336*(3400*B+630*M))*8/(7*4096^3)
    ≤ 0.001*B+0.002*M+0.050*N+0.002*O := by linarith

theorem holes_cutoff {V W B M N O : ℝ} (hB : 0 ≤ B) (hO : 0 ≤ O)
    (d : V+0.001*B+0.002*M+0.050*N+0.002*O ≥ W+3.5*B+0.01*M+0.14*(N+O)) :
    V ≥ W+3*B+0.008*M+0.09*(N+O) := by linarith

/-- The same shared vertex can be reached in two charts.
Only the difference of the two developed positions is used. -/
theorem charts_meet (x z u v : ℝ) (h : x+u=z+v) :
    z=x+(u-v) := by linarith

theorem charts_cycle (a b c d : ℝ) :
    (b-a)+(c-b)+(d-c)+(a-d)=0 := by ring

theorem charts_pair {x y z : ℝ} (h : x+z=y) (g : x=y) :
    z=0 := by linarith

/-- Each g step passes the next level, with the extra missing f case. -/
theorem charts_transport (i : ℝ) :
    (i+1)*(i+1+2)-i*(i+2)=1+2*(i+1) := by ring

theorem charts_flux (p q : ℝ) :
    max p 0-q= p/2+(|p|/2-q) := by
  rcases le_total p 0 with hp|hp
  · rw [max_eq_right hp, abs_of_nonpos hp]
    ring
  · rw [max_eq_left hp, abs_of_nonneg hp]
    ring

theorem charts_unpaid {a b c : ℝ} (h : c ≤ b) :
    max (a-b) 0 ≤ max (a-c) 0 := by
  exact max_le_max (by linarith) le_rfl

theorem charts_first {B M N O : ℝ} (hb : 0 ≤ B)
    (hn : 0 ≤ N) (ho : N ≤ O) :
    7.56*B+0.162*M+0.347*(N+O) ≤
      ((70-19.031-9.216-26.606)*B+(0.996-0.020-0.499-0.076-0.019-0.050)*M+
      (1.992-0.040-2.126-0.248-0.019-0.050)*N+1.992*O)/2-
      (0.001*B+0.004*M+0.052*N+0.004*O) := by linarith

theorem charts_second {B M N O : ℝ} (hb : 0 ≤ B)
    (hn : 0 ≤ N) (ho : N ≤ O) :
    3.94*B+0.078*M+0.264*(N+O) ≤
      ((70-21.878-11.060-29.161)*B+(0.996-0.020-0.561-0.153-0.039-0.059)*M+
      (1.992-0.040-2.216-0.461-0.039-0.059)*N+1.992*O)/2-
      (0.001*B+0.004*M+0.052*N+0.004*O) := by linarith

theorem charts_shell {B M N O : ℝ} (hb : 0 ≤ B) (hm : 0 ≤ M)
    (hn : 0 ≤ N) (ho : 0 ≤ O) :
    (40000*(M+N+O)+500*450*N+336*1130*N)*4/(3*4096^2)+
    (500*(1320*B+250*M)+336*(3400*B+630*M))*8/(7*4096^3)
    ≤ 0.001*B+0.004*M+0.052*N+0.004*O := by linarith

theorem charts_tilt {A D K : ℝ} (a : 0 ≤ A) (d : 0 ≤ D) (h : A-D = -2*K) :
    2*max K 0 ≤ D := by
  rcases le_total K 0 with hk|hk
  · rw [max_eq_right hk]
    linarith
  · rw [max_eq_left hk]
    linarith

theorem charts_short_first {B M N O W : ℝ} (hb : 0 ≤ B) (hm : 0 ≤ M)
    (hn : 0 ≤ N) (ho : N ≤ O) (hw : W ≤ 0.107*M+0.326*N+0.271*O) :
    7.5*B+0.05*M+0.049*(N+O) ≤
    7.56*B+0.162*M+0.347*(N+O)-0.995*W := by linarith

theorem charts_short_second {B M N O W : ℝ} (hb : 0 ≤ B) (hm : 0 ≤ M)
    (hn : 0 ≤ N) (ho : N ≤ O) (hw : W ≤ 0.107*M+0.326*N+0.271*O) :
    3.9*B+0.007*M+0.066*(N+O) ≤
    3.94*B+0.078*M+0.264*(N+O)-0.660*W := by linarith

theorem charts_count {p h d E s m : ℝ} (a : E ≤ p*(h-d))
    (b : p*h ≤ E+6*s) (c : s ≤ 3*m) :
    p*d ≤ 18*m := by linarith

theorem charts_ramp :
    (0.99:ℝ)<128/129 ∧ (128:ℝ)/127<1.01 ∧ (1:ℝ)/127>0.0055 := by
  norm_num

theorem charts_hole {x y a b : ℝ} (h₁ : a=b) (h₂ : x=y)
    (loop : a-x=b-y-1) : False := by linarith

/-- Part XVI. Strictly positive margins with the coarse separation of the strip. -/
theorem step_fan {a b : ℝ} (h : a+b ≤ Real.pi+0.03)
    (ha : (Real.pi+0.03)/2<a) (hb : (Real.pi+0.03)/2<b) : False := by
  linarith

theorem step_angle {a b c x : ℝ} (ha : |a-x|≤0.01) (hb : |b-x|≤0.01)
    (hc : |c-x|≤0.01) : |(a+b+c)/2-a-x/2|≤0.015 ∧ |(a-c)/2|≤0.01 := by
  rw [abs_le] at ha hb hc
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem step_angle_long {a b c x : ℝ} (ha : a≤x+0.00535)
    (hb : b≤x+0.000806) (hc : c≤x+0.00535) :
    (a+b+c)/2 ≤ 3*x/2+0.005753 := by linarith

theorem step_disk {q r d : ℝ} (hq : (0.9957/2)^2+0.82^2 ≤ q)
    (hr : 0.9957^2 ≤ r) (hd : d≤1.0043^2) : 0.90^2 < q+r-d := by linarith

theorem step_insert {gain cost : ℝ} (a : 3.48<gain) (b : cost≤3.4) :
    0.08<gain-cost := by linarith

theorem step_path (m : ℝ) :
    (0.0043*m+0.015*m^2)+0.0043+(3*m+1.5)*0.01=
    0.0043*(m+1)+0.015*(m+1)^2 := by ring

theorem step_identify {x : ℝ} (h : x≤0.578+0.0043*5+0.015*5^2)
    (sep : x=0 ∨ 0.9957≤x) : x=0 := by
  rcases sep with hg|hg
  · exact hg
  · linarith

theorem step_count {r m : ℝ} (hr : r ≤ 4.48+0.578) (h : m ≤ 1.155*r) :
    m < 6 := by linarith

theorem step_variance {q a v m e : ℝ} (h : q=a-v) (ha : 1-e≤a)
    (hv : v≤(2*(m-1)*e)^2/(1-e)) :
    1-e-4*(m-1)^2*e^2/(1-e)≤q := by
  rw [show 4*(m-1)^2*e^2=(2*(m-1)*e)^2 by ring]
  linarith

theorem step_height {f g r y a Y : ℝ} (hf : 0≤f) (hg : f≤g)
    (hr : f*y ≤ g*r) (hy : y≤Y+a) (h : 0≤Y+a) (ha : 0≤a) (hp : 0≤g) :
    f*y ≤ g*min r Y+g*a := by
  rcases le_total r Y with hh|hh
  · rw [min_eq_left hh]
    linarith [mul_nonneg hp ha]
  · rw [min_eq_right hh]
    linarith [mul_le_mul_of_nonneg_left hy hf, mul_le_mul_of_nonneg_right hg h]

theorem step_booking {s R P : ℝ} (h : 0.244≤R-P) :
    0.244*max s 0 ≤ R*max s 0-P*max s 0 := by
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right h (le_max_right _ _)

theorem step_sum_short {a b c d : ℝ} (ha : a≤0.741815) (hb : b≤0.072903)
    (hc : c≤0.013596) (hd : d≤0.003359) :
    a+b+c+d+0.008121<0.8399 ∧ a+b+c+d+0.006536<0.8383 := by
  constructor <;> linarith

theorem step_sum_long {a b c d : ℝ} (ha : a≤0.720918) (hb : b≤0.072903)
    (hc : c≤0.013596) (hd : d≤0.003359) :
    a+b+c+d+0.008121<0.819 ∧ a+b+c+d+0.006536<0.8174 := by
  constructor <;> linarith

theorem step_force {p q f : ℝ} (hq : 0.1115≤q)
    (h : (0.733≤p ∧ f<0.8399) ∨ (0.7127≤p ∧ f<0.819)) :
    0.0046<p+q-f := by
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> linarith

theorem step_force_all {p q f : ℝ} (hq : 0.1115≤q)
    (h : (0.733≤p ∧ f<0.8383) ∨ (0.7127≤p ∧ f<0.8174)) :
    0.006<p+q-f := by
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> linarith

theorem step_saving {f e : ℝ} (hf : 0.0046≤f)
    (he : e≤4500*(0.0000005)^2) : 0.000000001<0.0000005*f-e := by linarith

theorem step_exclusion {E E' P c : ℝ} (a : E-P*c<0.000000001)
    (b : P*c≤E') (h : 0.000000001<E-E') : False := by linarith

/-- Dot the four-edge identity with the first horizontal unit vector. -/
theorem wide_oriented {a b x y c : ℝ} (h : a+y=x+b*c) :
    b-a=y-x+b*(1-c) := by linarith

theorem wide_fan (x y z : ℝ) :
    (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]

theorem wide_corner {x y : ℝ} (hx : |x|≤0.04) (hy : |y|≤0.04) :
    (4:ℝ)/3*(x-y)^2+4/9*(x+y)^2≤4/3*(0.08:ℝ)^2 := by
  rw [abs_le] at hx hy
  have u : x^2≤(0.04:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤0.04+x by linarith [hx.1])]
  have v : y^2≤(0.04:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (show 0≤0.04+y by linarith [hy.1])]
  nlinarith [sq_nonneg (x+y)]

theorem wide_global :
    (0.578:ℝ)^2>0.329*1.007^2 ∧
    4/3*(0.08:ℝ)^2<0.0092*(1-5/3*0.0404) := by norm_num

theorem wide_stress :
    (2:ℝ)*0.25*(0.52+0.51*4*1.62^2+0.28*9*1.62^2+3*1.62*1.95)<11 := by
  norm_num

theorem wide_complete {B m v s e : ℝ} (b : 0≤B) (hm : m≤11.06*B)
    (hv : v≤39.3*B) (hs : s≤11*B) (h : 70*B-m-v-s≤2*e) :
    4.3*B≤e := by linarith

theorem wide_count {r l q : ℝ} (a : (r+l)/2+q<0.0875) :
    (r-1/64+l)/2+q<0.08 := by linarith

theorem wide_price {w B M N O : ℝ} (b : 0≤B) (n : 0≤N)
    (o : N≤O) (h : w≤0.08*M+0.326*N+0.271*O) :
    3.95*B+0.0056*M+0.0534*(N+O) ≤
    ((70-21.878-11.06-29.161)*B+(0.996-0.020-0.561-0.153-0.039-0.059)*M+
     (1.992-0.040-2.216-0.276-0.039-0.059)*N+1.992*O-1.91*w)/2 := by
  linarith

theorem wide_remote {B M N O : ℝ} (b : 0≤B) (m : 0≤M)
    (n : 0≤N) (o : N≤O) :
    3.9*B+0.003*M+0.027*(N+O) ≤
    3.95*B+0.0056*M+0.0534*(N+O)-(0.001*B+0.002*M+0.05*N+0.002*O) := by
  linarith

theorem wide_boundary {a b c d r s t : ℝ} (h : d≤a+b+c)
    (p : 0.9655*a≤r) (q : 0.9655*b≤s) (u : 0.9655*c≤t) :
    0.9655*d≤r+s+t := by linarith

theorem wide_short :
    (0.969:ℝ)^2<0.98^2*(1-(3*1.02*0.048)^2) := by norm_num

/-- Coefficients of (1+4*x+x^2)/(1-x)^5, after expansion of the denominator. -/
theorem row_circle_coeff (n : ℝ) :
    ((n+1)*(n+2)*(n+3)*(n+4) +
      4*n*(n+1)*(n+2)*(n+3) + (n-1)*n*(n+1)*(n+2))/24 =
    ((n+1)*(n+2)/2)^2 := by ring

theorem row_translate {m a b : ℝ} (h : a≤m) (hb : 0≤b)
    (g : 0.034<a-b) : 0.03<m := by linarith

theorem row_degree {e n a : ℝ} (h : 3.36<e) (k : n≤2) (f : a<1.325) :
    0.035<e-n-a := by linarith

theorem row_gap_angles {x y z : ℝ} (hx : 114.94≤x) (hy : 114.94≤y)
    (hz : 57.42≤z) : 360<x+y+3*z := by linarith

theorem row_three_turns :
    (0.04:ℝ)^2+(1.02*0.144)^2 < 0.154^2 ∧
    (0.989:ℝ)*0.836-0.147*0.550>0.745 ∧
    (0.895:ℝ)+0.147*0.550<0.976 := by norm_num

theorem row_two_steps {a b c d : ℝ} (h : a+b+c+d=0)
    (u : |a-d|<0.154) (v : |b-c|<0.154) : |a+b|<0.154 := by
  rw [abs_lt] at *
  constructor <;> linarith [u.1,u.2,v.1,v.2]

theorem row_frame :
    ((0.04:ℝ)*0.072+2*1.02*0.144)/4<0.076 ∧
    (4:ℝ)^2*(1-0.076^2)>(2.968+1.02)^2 ∧
    (4-0.98*(1-0.244^2/2):ℝ)^2+(1.02*0.244)^2<3.065^2 := by norm_num

theorem row_single {e a : ℝ} (h : e<3.385) (g : 3.426077≤a) :
    0.03<a-e := by linarith

theorem row_double {e a b : ℝ} (h : e<3.385)
    (g : 6.516399≤a) (f : 0.374040≤b) : 0.12<a+b-2*e := by linarith

theorem row_two_flanks {x y b c : ℝ} (hb : 57.42≤b) (hc : 57.42≤c)
    (s : x+y+b+c=360) : x≤122.58 ∨ y≤122.58 := by
  by_cases h : x≤122.58
  · exact Or.inl h
  · exact Or.inr (by linarith)

theorem row_winding {n e f a b r : ℤ} (g : n-e+f=2)
    (s : 2*e=a+b+3*(f-2)+r) (p : 5≤a) (q : 4≤b) (h : 0≤r) :
    9≤3*n-e := by linarith

theorem row_outer {n e f m r : ℤ} (g : n-e+f=2)
    (s : 2*e=m+3*(f-1)+r) (p : 5≤m) (q : 0≤r) (h : 3*n-e<9) :
    m=5 ∧ r=0 := by
  constructor <;> linarith

theorem row_attachment {d a b : ℝ} (g : 9*0.445≤d)
    (h : a<1.877) (k : b≤1+0.654) : 0.47<d-a-b := by linarith

theorem row_exclusion {E C F : ℝ} (a : E-C≤0.03) (b : C≤F) :
    E-F≤0.03 := by linarith

/-- The two open halves and the four shared seam edges. -/
theorem level_half {s l c q u : ℝ}
    (h : s+l+c+q<0.954) (a : 2*u≤s+l) (b : 0≤c) (d : 0.89≤q) :
    u<0.032 := by linarith

theorem level_triangles {s l c u : ℝ} (h : s+l+c<0.954)
    (a : 2*u≤s+l) (g : 0.068<c) : u<0.443 := by linarith

theorem level_altitude {x y r : ℝ} :
    4*y^2 = 2*(x^2+y^2+((r-x)^2+y^2))-r^2-(2*x-r)^2 := by ring

theorem level_root {a b x y : ℝ} (h : x^2≤a+b*x) (s : a+b*y<y^2)
    (p : b≤2*y) : x<y := by
  by_contra! q
  nlinarith [mul_nonneg (sub_nonneg.mpr q) (show 0≤x+y-b by linarith)]

theorem level_turn {t : ℝ} (h : t*(1-t)<0.145*0.855)
    (b : t≤0.8) : t<0.145 := by
  by_contra! q
  nlinarith [mul_nonneg (sub_nonneg.mpr q) (show 0≤0.855-t by linarith)]

theorem level_pressure {r p a f : ℝ}
    (g : r≤p+a+f) (hp : p≤17.3) (ha : a≤140*0.007/0.854) (hf : f≤0.25) :
    r<19 := by linarith

theorem level_projection {t : ℝ} (h : 0.39≤t) (k : t≤1) :
    (t+0.023)^2≤1.05*t := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]

theorem level_radial {b p a : ℝ} (h : b≤82+21*p)
    (k : 0≤p) (c : 0.39≤a) (u : a≤1) :
    b*(a+0.023)^2 ≤ 1.05*(82+21*(p*a)) := by
  calc
    _ ≤ (82+21*p)*(a+0.023)^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ ≤ (82+21*p)*(1.05*a) := mul_le_mul_of_nonneg_left (level_projection c u)
      (by linarith)
    _ ≤ _ := by linarith

theorem level_lift :
    (17.3:ℝ)*(3*0.00037+16*0.00037^2) +
    (4*220*0.9+2*140*3)*0.00037^2+0.0005<0.02 := by norm_num

theorem level_cost :
    (2:ℝ)*(1.05/4*(3*82+21*19)+0.251*17.3+
      9*0.007^2*1700+1.001*7)*0.007^2+0.004*0.25+0.001<0.02 := by norm_num

theorem level_residual {r : ℝ} (h : 0.000002*r ≤ 0.00000006+14400*0.000002^2) :
    4*r<0.25 := by linarith

/-- Counts on a strip after capping its two ends. -/
theorem seam_euler {n e f a b r : ℤ}
    (h : n-e+f=2) (k : 2*e=a+b+3*(f-2)+r) : 3*n-e-b=a+r := by
  linarith

theorem seam_comparison {e h u w s k : ℝ}
    (p : 0.445*(8+k)+w+u≤e+4*h-s+u) (g : h<1.2902)
    (b : e≤4*1.288873+0.00005) :
    0.445*k+w+s<4*(1.288873+1.2902)+0.00005-8*0.445 := by linarith

theorem seam_exterior {s w k : ℝ}
    (h : 0.445*k+w+s<4*(1.288873+1.2902)+0.00005-8*0.445)
    (g : 6.627≤s) : 0.445*k+w<0.13 := by linarith

theorem seam_variance (a b c d : ℝ) (h : a+b+c+d=0) :
    2*(a^2+b^2+c^2+d^2) ≤ (b-a)^2+(c-b)^2+(d-c)^2+(a-d)^2 := by
  rw [show d = -(a+b+c) by linarith]
  nlinarith [sq_nonneg (a+c)]

theorem seam_phase (t : ℝ) :
    2.7*2*(t/6+0.008)^2 ≤ 0.17*t^2+0.003 ∧
    3.032*2*(t/6+0.008)^2 ≤ 0.20*t^2+0.003 := by
  constructor
  · nlinarith [sq_nonneg (t-0.36)]
  · nlinarith [sq_nonneg (t-((4*3.032*0.008/6)/(2*(0.2-3.032/18))))]

theorem seam_cost {s p q w k : ℝ}
    (h : 0.445*k+w+s+q<4*(1.288873+1.2902)+0.00005-8*0.445)
    (a : 4*1.4586+0.57*0.08-10.2*0.008-2.7*p≤s)
    (b : 2.7*p≤0.17*w+0.003) : 0.445*k+0.83*w+q<0.961 := by
  linarith

theorem seam_midpoint (a b x y : ℝ) :
    (a-x)^2+(b-y)^2+(a+x)^2+(b+y)^2 =
    2*(a^2+b^2)+2*(x^2+y^2) := by ring

theorem seam_tip_credit {v c w t u z : ℝ}
    (h : 0.1864-v-c≤t) (g : c≤0.30*w+2*0.0024+0.10*u+0.0015)
    (s : v≤z) : 0.1864-0.0065-z ≤ t+0.30*w+0.10*u := by linarith

theorem seam_pair_charge {x y z : ℝ} :
    0.81 < x^2 + 0.83*(y^2+z^2) - 0.022 +
    0.56*(2-4*0.08-2*x/3-2*1.46*((y+z)/6+0.008)) := by
  nlinarith [sq_nonneg (x-0.56/3), sq_nonneg (y-0.56*1.46/(6*0.83)), sq_nonneg (z-0.56*1.46/(6*0.83))]

theorem seam_tip_cases :
    (0.961:ℝ)-0.445-3*(0.1864-0.0065)+0.503*0.12 < 0.70*0.053 ∧
    (0.961:ℝ)-4*(0.1864-0.0065)+0.503*0.08 < 0.70*0.403 ∧
    (0.961:ℝ)-0.81-2*(0.1864-0.0065)+0.503*0.16 < 0 := by norm_num

theorem seam_transfer {x y z t : ℝ} (g : x^2+y^2+2*z=t) :
    z=t/2-(x^2+y^2)/2 := by linarith

theorem seam_two_paths {n t a b h : ℝ}
    (g : t≤n*(h+a)) (p : t≤n*(h+b)) :
    t-n/2*(a+b)≤n*h := by linarith

theorem seam_absorb {p t w : ℝ} (h : 0≤p) (k : p≤0.166) (b : 0≤w)
    (g : 0.166*t≤0.35*w+0.0026) : 0.166*(p*t)≤0.166*(0.35*w)+p*0.0026 := by
  linarith only [mul_le_mul_of_nonneg_left g h, mul_le_mul_of_nonneg_right k b]

theorem seam_small_cost :
    -4*(0.001326:ℝ)+0.00005+4*(1.4594-1.4586)+10.532*0.08^2+
    0.003+8*0.192*0.0026/0.166<0.65*0.145 := by norm_num

theorem seam_root {t : ℝ} (a : 0.15≤t) (b : t≤0.55) :
    0.099+1.45*t^2<t ∧ 0.115+1.37*t^2<t := by
  have h : 0≤(t-0.15)*(0.55-t) := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)
  constructor <;> nlinarith

theorem crest_cover :
    4 - 2*(0.855:ℝ) > 2*1.055 ∧ (2:ℝ)/2 > 0.855 := by norm_num

theorem crest_kernel {E : ℝ}
    (h : 0 ≤ E - 0.572*(0.572/4.095)*9 + (4.095/2)*(0.572/4.095)^2*9) :
    0.359 < E := by linarith

theorem crest_budget {E m W : ℝ}
    (h : 0.445*m+W+0.359 ≤ E) (p : 4 ≤ m)
    (q : E ≤ 4*1.288873+0.00001) : W < 3.017 := by linarith

theorem crest_force {f : ℝ}
    (h : 0.000026*f-14400*0.000026^2 ≤ 0.00001) :
    f < 0.78 := by linarith

theorem crest_forward {t x y s : ℝ}
    (h : s^2 ≤ (x-s)^2+y^2) (g : x^2+y^2=t) : 2*s*x ≤ t := by nlinarith

theorem crest_two_stars {A B W w f r : ℝ}
    (a : f ≤ 26*A+r+0.78) (b : f ≤ 26*B+r+0.78) (c : w+A+B ≤ W)
    (d : 3.086 ≤ w+(f-r)/13) : 3.017 < W := by linarith

theorem crest_split {t : ℝ} :
    t/0.13 + (0.13-t)/0.13 = 1 := by ring

theorem crest_projection {a b x y : ℝ} (h : 0.88^2 ≤ x^2+y^2)
    (g : y^2 ≤ a^2) (k : b^2 ≤ 0.88^2-a^2) : b^2 ≤ x^2 := by linarith

theorem crest_last_gap {a b c : ℝ}
    (h : a+b+c=4) (g : 0.84 ≤ a) (j : a ≤ b) (k : b ≤ c)
    (m : a ≤ 0.92) : 1.54 ≤ c ∧ c ≤ 2.32 := by constructor <;> linarith

theorem crest_orbit {q e j : ℝ}
    (h : q ≤ 3.362) (g : 3.38212 ≤ e) (k : j ≤ 0.00053) :
    0.001 < e-j-q := by linarith

theorem crest_pair {q e j p : ℝ}
    (h : q ≤ 2*2.873) (g : 3.38212 ≤ e) (k : j ≤ 0.00053) (m : p ≤ 1.005) :
    0.001 < 2*(e-j)-q-p := by linarith

theorem crest_triple {q e j p : ℝ}
    (h : q ≤ 3*2.683) (g : 3.38212 ≤ e) (k : j ≤ 0.00053) (m : p ≤ 2.084) :
    0.001 < 3*(e-j)-q-p := by linarith

theorem crest_tall {q e j p : ℝ}
    (h : q ≤ 2*2.683+1.594) (g : 3.38212 ≤ e) (k : j ≤ 0.00053)
    (m : p ≤ 3*1.005) : 0.001 < 3*(e-j)-q-p := by linarith

theorem crest_span {q e j p : ℝ}
    (h : q ≤ 1.328) (g : 3.38212 ≤ e) (k : j ≤ 0.00053)
    (m : p ≤ 2*1.005) : 0.001 < e-j-q-p := by linarith

/- Parts XXII and XXIII. Scalar implications independent of the integer scans. -/

theorem joint_tilt {I T f F k μ : ℝ}
    (h : I - μ*f ≤ T) (q : f ≤ k*F) (p : 0 ≤ μ) : I ≤ T+μ*k*F := by
  linarith [mul_le_mul_of_nonneg_left q p]

theorem joint_delete {I k e j : ℝ}
    (h : I ≤ k*3.38159-0.001) (p : 0 < k) (q : 3.38212 < e) (s : j ≤ 0.00053) :
    0.001 < k*(e-j)-I := by
  linarith [mul_lt_mul_of_pos_left (show (3.38159:ℝ) < e-j by linarith) p]

theorem joint_two {I : ℝ} (h : I ≤ 3.241224+2.505586+1.005) :
    I < 6.76218 := by linarith

theorem joint_first {I G : ℝ}
    (p : I-0.025*G ≤ 2.853018+0.497001) (q : G ≤ 0.78) :
    I < 3.37 := by linarith

theorem joint_loss {r x y : ℝ} (h : r^2=x^2+y^2) (a : r ≤ 1.31) (l : 0.84 ≤ r)
    (b : 0.84 ≤ y) : 0.28 < r-x := by
  by_contra! g
  have t : r-0.28 ≤ x := by linarith
  have u : (r-0.28)^2 ≤ x^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr t) (show 0 ≤ x+(r-0.28) by linarith)]
  nlinarith

theorem joint_stretch {s U V : ℝ}
    (a : 0.56 ≤ s) (b : 1.1*s-4*0.02 ≤ V) (c : U+V < 3.017) :
    U < 2.572 := by linarith

theorem joint_collective {f : ℝ}
    (h : 3*0.000015*f-3*14400*0.000015^2 ≤ 0.00001) : f < 0.44 := by linarith

theorem joint_charge {a b C : ℝ} (h : a+b ≤ 3*0.015*C) (p : C < 2.572) :
    (a+b)/3 < 0.03858 := by linarith

theorem joint_triple {I A : ℝ}
    (q : I ≤ 3*(2.297502+0.260742+0.082159+0.012*0.44)+3*0.015*2.572) (p : A ≤ 2.084) :
    I+A < 3*3.38159-0.001 := by linarith

theorem joint_local_force {f : ℝ}
    (p : 0.000145*f-472*0.000145^2 ≤ 0.00001) : f < 0.14 := by linarith

theorem joint_summit {I : ℝ} (q : I ≤ 1.626702+1.005+0.742) :
    I < 3.38 := by linarith

theorem rim_phase {x s W : ℝ} (a : x ≤ 1.708*(s/6+0.012)^2)
    (p : s^2 = W) : 3.2*x ≤ 0.20*W+0.004 ∧ 3.532*x ≤ 0.22*W+0.004 := by
  constructor
  · nlinarith [sq_nonneg (s-0.22), sq_nonneg (s-0.24)]
  · nlinarith [sq_nonneg (s-0.22), sq_nonneg (s-0.24)]

theorem rim_first_placement {E S k W U Y : ℝ}
    (a : 0.445*k+U+S+4*1.4586+0.57*4*0.007-10.2*(Y+4*0.007^2)
      -(0.20*W+0.004) ≤ E)
    (q : E ≤ 6.756342) (p : Y ≤ 0.10^2) : 0.445*k+U-0.20*W+S < 1.014 := by
  linarith

theorem rim_shared {c T : ℝ} (a : 0.755 ≤ c)
    (p : 2*(0.1864-0.0075)-0.503*(2*0.007+2*0.075) ≤ T) :
    1.014 < c+T := by linarith

theorem rim_one_square {U T : ℝ}
    (a : 0.445+0.72*U+T < 1.014)
    (b : 3*(0.1864-0.0075)-0.503*(3*0.007+0.075) ≤ T) :
    U < 0.113 := by linarith

theorem rim_triangles {U T : ℝ}
    (a : 0.72*U+T < 1.014)
    (b : 4*(0.1864-0.0075)-0.503*(4*0.007) ≤ T) :
    U < 0.435 := by linarith

theorem rim_five_faces {z U : ℝ}
    (p : z^2 ≤ (5*0.193^2+4*0.322^2+2*0.381^2)*U) (q : U ≤ 0.13) :
    z < 21*3.1415/180 := by nlinarith

theorem rim_stress {U W T X Y : ℝ}
    (a : U ≤ -4*0.001326+0.00005+4*(1.4594-1.4586)+10.532*Y+3.532*X+T)
    (b : 3.532*X ≤ 0.22*W+0.004) (c : Y ≤ 0.10^2) :
    0.78*W+(U-W)-T < 0.108 := by linarith

theorem rim_strain {A L : ℝ} (p : 0.166*13.7*A ≤ 0.166*0.108+8*L*0.0015)
    (q : L ≤ 0.192) : A < 0.095^2 := by linarith

theorem rim_inverse {δ : ℝ} (p : δ ≤ 1.10*0.095+1.45*δ^2)
    (q : δ ≤ 0.556) : δ < 0.15 := by
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr q)]

/- Part XXIV. Short exterior walks. -/
theorem five_diagonal {a b s : ℝ}
    (p : 1.834 ≤ a) (q : 1.31 ≤ b) (h : a^2+b^2 ≤ s) : 4*1.083^2 < s := by
  nlinarith

theorem five_next {x : ℝ} (p : x ≤ 0.15) (q : x ≤ 0.115+1.37*x^2) :
    x < 0.144 := by
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr p)]

theorem five_lift {u v w : ℝ} (h : u^2+v^2 ≤ w) :
    (1.48*u+1.75*v)^2 ≤ (1.48^2+1.75^2)*w := by
  nlinarith [sq_nonneg (1.75*u-1.48*v)]

theorem five_error {z : ℝ}
    (h : z^2 ≤ 0.083^2+1.083*0.222^2) : z < 0.25 := by nlinarith

theorem five_shell {s : ℝ}
    (h : s^2 ≤ 0.13*(4*(0.716/6)^2+(0.70*1.083^4/6)^2)) :
    1.625 < 1.732-s := by nlinarith

theorem five_far {r d : ℝ} (p : 8 < r) (q : 0.859*r-0.128 ≤ d) :
    6.74 < d := by linarith

theorem five_one {q : ℝ}
    (a : q ≤ 2+0.116+2*0.194+2*0.05+0.178) : 0.59 < 3.38159-q := by linarith

theorem five_two {q : ℝ}
    (a : q ≤ 4+4*0.116+2*0.194+4*0.05+2*0.178+1.005) :
    0.34 < 2*3.38159-q := by linarith

theorem five_three {q : ℝ}
    (a : q ≤ 6+7*0.116+2*0.194+6*0.05+3*0.178+2*1.005+0.085) :
    0.01577 ≤ 3*3.38159-q := by linarith

theorem five_exterior {u s : ℝ}
    (h : 0.445+u+s ≤ 6.756342) (p : 0.13 ≤ u) : s < 6.182 := by linarith

/-- Part XXV. The angle estimate uses the two sides shared with the fan. -/
theorem six_corner {s : ℝ}
    (p : s^2 ≤ 0.13*(6*0.28^2+3*0.24^2+2*0.18^2)) : s < 0.31 := by
  nlinarith

theorem six_rim {s u : ℝ} (p : s ≤ 0.60*u+4*0.0155) (q : u < 0.13) :
    s < 0.14 := by linarith

theorem six_face {e t : ℝ} (h : 5*(5-e)+2*e-t = 4) :
    (4*(5-e)+2*e)-t = e-1 := by linarith

theorem six_disk {a b c : ℝ} (p : a ≤ 2) (q : b ≤ 2) (r : c ≤ 1) :
    a+b+c < 6 := by linarith

theorem six_depth {x y : ℝ} (p : x^2+y^2 ≥ 1.31^2) (q : x^2 ≤ 0.542^2)
    (t : -0.4 ≤ y) : 1.192 < y := by
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr h)]

theorem six_projection {x y : ℝ} (h : 0 ≤ x) (p : 0.945^2 ≤ x^2+y^2)
    (q : y^2 ≤ 0.144^2) : 0.93 < x := by nlinarith

theorem six_second {d : ℝ} (h : d^2 ≤ 0.083^2+1.083*0.512^2) :
    d < 0.54 := by nlinarith

theorem six_tail {r d : ℝ} (h : 8 < r) (p : 0.859*r-0.546 ≤ d) :
    6.32 < d := by linarith

theorem six_leaf {q : ℝ} (p : q ≤ 1+2.189125+0.004) :
    0.037 < 3.38159-q := by linarith

theorem six_pentagon {q : ℝ} (p : q ≤ 2*1.005+0.089+0.989961+0.266665+0.004) :
    0.02159 < 3.38159-q := by linarith

theorem six_split {q : ℝ} (p : q ≤ 2*2.782+1.005) :
    0.037 < 2*3.38159-q := by linarith

theorem six_single {q : ℝ} (p : q ≤ 2.185+0.216+0.465) :
    0.02159 < 3.38159-q := by linarith

theorem six_double {q : ℝ} (p : q ≤ 2*(2.185+0.216+0.465)+1.005) :
    0.02159 < 2*3.38159-q := by linarith

theorem six_gap {x y z : ℝ} (p : 0.02159 ≤ x-y) (q : 0.01577 ≤ y-z) :
    z+0.037 < x := by linarith

theorem six_exterior {s u : ℝ} (p : 0.13 ≤ u) (q : 2*0.445+u+s ≤ 6.756342) :
    s < 5.737 := by linarith

theorem six_higher {s u m : ℝ} (p : 7 ≤ m) (t : 0 ≤ u)
    (q : (m-4)*0.445+u+s ≤ 6.756342) : s < 5.422 := by linarith

/-- Part XXVI. Scaling the masses of two alternating slabs separately. -/
theorem opposed_quadratic {x y s : ℝ} (px : 0 ≤ x) (py : 0 ≤ y) (ps : 0 ≤ s)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a*b*s ≤ a^2*x+b^2*y) :
    s^2 ≤ 4*x*y := by
  rcases py.eq_or_lt with hy | hy
  · have q := h s (x+1) ps (by linarith)
    rw [← hy] at q ⊢
    nlinarith
  · have q := h (2*y) s (by linarith) ps
    by_contra! r
    nlinarith [mul_pos hy (sub_pos.mpr r)]

theorem opposed_short {d h : ℝ} (p : 0.88^2 ≤ d^2+h^2) (q : h ≤ 0.17) :
    1.06^2 < d^2+(1.06-h)^2 := by nlinarith

theorem opposed_tilt {d h : ℝ} (p : 0.88^2 ≤ d^2+h^2)
    (q : 0 ≤ d) (r : 0.17 ≤ h) (t : h ≤ 0.70) :
    1.06 < d+0.55 := by nlinarith

theorem opposed_contact {e m u s : ℝ}
    (p : 3*0.572 < s) (q : s ≤ 2*(e-0.445*m-u)) :
    0.858 < e-0.445*m-u := by linarith

theorem opposed_count {e m u : ℝ}
    (p : e ≤ 4*1.288873+0.00001) (q : 0.858 ≤ e-0.445*m-u) (r : 0 ≤ u) :
    m < 10 ∧ u+0.445*(m-4) < 2.518 := by constructor <;> linarith

theorem opposed_nine {e u : ℝ}
    (p : e ≤ 4*1.288873+0.00001) (q : 0.858 ≤ e-0.445*9-u) :
    u < 0.293 := by linarith

theorem opposed_exterior {r s : ℝ} (p : r ≤ 5.155502-9*0.445)
    (q : s^2 ≤ 4*3.3808*r) : s < 3.945 := by nlinarith

theorem opposed_reflection {r : ℝ} (p : 3.38159-3*0.445+0.26 ≤ 2*r) :
    5.155502-9*0.445 < r := by linarith

theorem opposed_pair {r e u : ℝ} (p : u ≤ 0.445*e)
    (q : 2*3.38159-1.005-(6-e)*0.445-u ≤ 2*r) :
    5.155502-9*0.445 < r := by linarith

theorem opposed_depth {z t g d : ℝ} (p : g+d ≤ z) (q : g+d ≤ t)
    (r : z+t-g < 0.855) : g+2*d < 0.855 := by linarith

theorem opposed_reserve {r : ℝ}
    (p : 3.38159-3*0.445+0.26 < 2*r ∨ 2*3.38159-6*0.445-0.59 < 2*r ∨
      2.31 ≤ 2*r) : 1.153295 < r := by
  rcases p with h | h | h <;> linarith

theorem opposed_eight {e m u : ℝ} (p : e ≤ 5.155502)
    (q : 1.153295 ≤ e-0.445*m-u) (r : 0 ≤ u) :
    m < 9 ∧ u+0.445*(m-4) < 2.223 := by constructor <;> linarith

theorem opposed_weight {e u : ℝ} (p : e ≤ 5.155502)
    (q : 1.153295 ≤ e-0.445*8-u) : u < 0.443 := by linarith

theorem opposed_obstruction {e u : ℝ} (p : e ≤ 5.155502)
    (r : 0 ≤ u) : 2*(e-0.445*8-u) < 2*3.38159-6*0.445-0.59 := by linarith

theorem opposed_third {h z : ℝ} (p : h < 0.4275) (q : 2*z-h < 0.855) :
    z < 0.642 := by linarith

theorem opposed_clearance {l x y v : ℝ}
    (a : 0 ≤ l) (b : l ≤ x) (c : 0 ≤ v) (d : v ≤ y)
    (e : 0.855^2 ≤ l^2+v^2) : 0.855^2 ≤ x^2+y^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ x+l by linarith),
    mul_nonneg (sub_nonneg.mpr d) (show 0 ≤ y+v by linarith)]

/-- Part XXVII. At deficit eight all short pairs must be edges. -/
theorem last_block {a c r : ℝ} (p : 0.916 ≤ a) (q : a ≤ c)
    (h : a^2+c^2 ≤ r^2) (b : r^2 ≤ 1.31^2) : a < 0.927 ∧ c < 0.937 := by
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr q)
    (show 0 ≤ c+a by linarith)]

theorem last_weight {w p q : ℝ} (h : p + q ≤ w) (a : 0.31 ≤ p) (b : 0.24 ≤ q) :
    0.443 < w := by linarith

theorem last_compare {s u e : ℝ} (p : s ≤ 2*(e-8*0.445-u)) (q : e ≤ 5.155502) :
    s+2*u < 3.191010 := by linarith

theorem last_deletion {a b : ℝ} (p : a < 1.75) (q : b ≤ 1.626702) :
    0.00001 < 3.38159-a-b := by linarith

theorem last_deeper {a b : ℝ} (p : a < 2.05) (q : b ≤ 1.328) :
    0.00001 < 3.38159-a-b := by linarith

theorem last_new_site {a b c d y : ℝ}
    (p : c ≤ d) (q : y+d-(a+b) < 0.855) :
    y < 0.855+a+b-c := by linarith

theorem last_initial {h z : ℝ} (p : h < 0.70) (q : 2*z-h < 0.855) :
    z < 0.7775 := by linarith

theorem last_nearest {t x l : ℝ} (p : l ≤ t) (q : t ≤ 2)
    (h : 4-t = x) : 2 ≤ x ∧ x ≤ 4-l := by constructor <;> linarith

theorem last_bill {s u v w : ℝ}
    (a : v ≤ s) (b : w ≤ u) (c : 3191010 ≤ 1000000*(v+2*w)) :
    3.191010 ≤ s+2*u := by linarith

theorem last_seven {m : ℤ} (p : m ≤ 8) (q : m ≠ 8) : m ≤ 7 := by
  omega


/-- Part XXVIII. Projection of a four-step arc and a common chord. -/
theorem seven_chord {v e loss : ℝ} (p : v ≥ 1.732-loss-0.22*e^2)
    (q : loss ≤ 0.612) (r : e^2 ≤ 0.267^2) : 1.10 < v := by linarith

theorem seven_square {d : ℝ} (p : 0 ≤ d)
    (q : d^2 ≤ 3 + 2*2.237*0.083 + 0.083^2) : d < 1.84 := by
  nlinarith

theorem seven_polygon {e t : ℤ} (h : e ≤ 2) (q : 0 ≤ t)
    (p : 60-39*e+60*t < 42) : t = 0 := by omega

theorem seven_disk {x y z : ℤ} (p : x ≤ 4) (q : y ≤ 2) (r : z ≤ -1) :
    x+y+z < 6 := by omega

theorem seven_rim {s u e h : ℝ} (p : s ≤ 2*(e-7*0.445-u))
    (q : 4.20 ≤ s+2*u) (a : h ≤ 1.288873) :
    4*h+0.055 < e := by linarith

theorem seven_direction {x y : ℝ} (p : 0 ≤ y) (q : y ≤ 0.998*x)
    (s : x^2 ≤ y^2 + x^2*(3/1024)) : x = 0 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr q) (show 0 ≤ 0.998*x+y by linarith)]

theorem seven_extra {c : ℝ} (p : c ≤ 0.375800+0.032882+0.00106) :
    c < 0.410 := by linarith

theorem seven_first {e : ℝ} (p : 0.01577+3*(0.178-0.099)+2*(0.194-0.150) ≤ e) :
    0.34 < e := by linarith

theorem seven_second {y e : ℝ} (p : 0.34 ≤ y)
    (q : y+0.02618+2*(0.465-0.271) ≤ e) : 0.75 < e := by linarith

theorem seven_table {y c : ℝ}
    (p : (0 ≤ y ∧ c ≤ 1.03) ∨ (0.015 ≤ y ∧ c ≤ 3.31) ∨
         (0.187 ≤ y ∧ c ≤ 3.11) ∨ (0.194 ≤ y ∧ c ≤ 3.52) ∨
         (0.865 ≤ y ∧ c ≤ 3.93) ∨ (0.36 ≤ y ∧ c ≤ 3.63) ∨
         (0.75 ≤ y ∧ c ≤ 4.04)) : 0.055 < 3.38159+y-c := by
  rcases p with h|h|h|h|h|h|h <;> rcases h with ⟨a,b⟩ <;> linarith

theorem seven_higher {e h s u m : ℝ} (p : e ≤ 4*h+0.015)
    (q : h ≤ 1.288873) (a : 8 ≤ m) (b : s ≤ 2*(e-0.445*m-u)) :
    s+2*u < 3.223 := by linarith

theorem seven_next {p a : ℝ} (q : p < 2.27) (r : a ≤ 1.1100928) :
    0.00001 < 3.38159-p-a := by linarith

theorem seven_preserve {m d : ℤ} (p : 8 ≤ m) (q : 0 ≤ d) :
    5 ≤ m-3+d := by omega

theorem seven_descent {e y h : ℝ} (p : e ≤ 4*h+0.015)
    (q : 0.00001 < e-y) : y < 4*h+0.015 := by linarith

theorem seven_profile {u : ℝ} (h : u ≤ 8*36*0.00466*0.00548) :
    u < 0.00736 := by linarith

theorem seven_exterior {s : ℝ}
    (p : s^2 ≤ 4*(5.155502-7*0.445-0.13)*3.3808) :
    s < 5.083 := by nlinarith


/-- Part XXIX. Edge prices in interior fans. -/
theorem band_five {u t : ℝ} (p : u ≤ 0.98)
    (q : t ≤ 0.95*u+5*0.023) : t < 1.047 := by linarith

theorem band_seven {u t : ℝ} (p : u ≤ 0.98)
    (q : t ≤ 0.85*u+7*0.03) : t < 1.047 := by linarith

theorem band_six {u t : ℝ} (p : u ≤ 0.55-0.3709)
    (q : t ≥ 0.262-5*0.0234-0.8*u) : 0 < t := by linarith

/-- Numerator after subtracting the constant and linear cosine terms. -/
theorem band_cosine (u v w : ℝ) :
    (1+v)^2+(1+w)^2-(1+u)^2-(1+v)*(1+w)*(1-(2*u-v-w)) =
      -(u^2)+2*u*(v+w)+(-3+2*u-v-w)*v*w := by ring

theorem band_triangle (a b c x y z : ℝ) (h : x+y+z = 0) :
    a*x+b*y+c*z = (a-b)*x+(c-b)*z := by
  rw [show y = -x-z by linarith]
  ring

theorem band_bootstrap {x : ℝ} (h : 0.415 ≤ x) (k : x ≤ 1.571)
    (p : x ≤ 0.338+0.147*x+x^3/6) : False := by
  have m : 0 ≤ (x-0.415)*(1.571-x)*(x+1.571+0.415) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

theorem band_angles {x : ℝ} (p : x ≤ 0.239+0.147*0.415+0.415^3/6) :
    x < 0.315 := by linarith

theorem band_sum {p q r s : ℝ} (h : 2.2*p+1.6*q ≤ 9.6*r)
    (k : 22.5*(1-0.00466*2.26)^2*r-2.2*p-1.6*q ≤ s)
    (n : 0 ≤ r) : 12.42*r ≤ s := by linarith

theorem band_compression (t d : ℝ) :
    22.72*(t-d)^2 ≤ 78*t^2 + 22.72*78/(78-22.72)*d^2 := by
  linarith [sq_nonneg ((78-22.72)*t+22.72*d)]

theorem band_turn {h d z : ℝ} (n : 0 ≤ z)
    (p : d^2 ≤ h^2*z/4)
    (q : h^2 ≤ (0.315+0.00466)^2) :
    0.78*z+22.72*78/(78-22.72)*d^2 ≤ 1.6*z := by
  linarith [mul_le_mul_of_nonneg_right q n]

theorem band_rim_turn {h d z : ℝ} (n : 0 ≤ z)
    (p : d^2 ≤ h^2*z/4)
    (q : h^2 ≤ (0.415+0.00466)^2) :
    0.78*z+22.72*78/(78-22.72)*d^2 ≤ 2.2*z := by
  linarith [mul_le_mul_of_nonneg_right q n]

theorem band_radial {x t z : ℝ} (p : x ≤ t^2) (q : t^2 ≤ z) :
    22.72*x ≤ 21.2*t^2+1.6*z := by linarith [sq_nonneg t]

theorem band_shells {x : ℝ}
    (p : x ≤ (139/9 + 144*3/64 + 283*(0.188-1/9-3/64))*
      (1+0.0032*2.26)^2/3) : x < 10.38 := by linarith

theorem band_energy {e h b s l : ℝ} (p : 12.42*b ≤ s) (q : -10.38*b ≤ l)
    (r : 2*(e-4*h) = s+l) : 4*h+1.02*b ≤ e := by linarith

theorem band_cost {e h b : ℝ} (p : 0.36 ≤ 0.086+19.8*b)
    (q : 4*h+1.02*b^2 ≤ e) : 4*h+0.00019 < e := by
  nlinarith [sq_nonneg (b-0.274/19.8)]

theorem band_dichotomy {b u : ℝ} (p : 1.02*b^2 ≤ 0.00001)
    (q : u ≤ 0.086+19.8*b) (r : 0 ≤ u) : u^2 < 0.022 := by
  have h : b < 0.003133 := by nlinarith
  nlinarith

theorem band_patches {n u : ℝ} (p : n*0.55 ≤ 3*u)
    (q : u < 2.223) : n < 13 := by linarith

theorem band_disjoint {n u : ℝ} (p : n*0.55 ≤ u)
    (q : u < 2.223) : n < 5 := by linarith

theorem band_exterior {s : ℝ}
    (p : s^2 ≤ 4*(5.155502-4*0.445-0.55)*3.3808) :
    s < 6.182 := by nlinarith


/-- Part XXX. Signed local tests and mixed five-row patches. -/
theorem coupled_lift {a b : ℝ} (h : a ≤ 0.318+b)
    (p : b ≤ 0.142*a+a^3/6) (q : a ≤ 1.571) : a < 0.382 := by
  by_contra! k
  have m : 0 ≤ (a-0.382)*(1.571-a)*(a+1.571+0.382) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

theorem coupled_row {x y : ℝ} (h : x ≤ 0.68*y+4*0.025)
    (p : y ≤ 0.7) : x < 4*1.015*0.142 := by linarith

theorem coupled_diagonal {x : ℝ} (h : x ≤ 0.227013+0.064) :
    x < 0.293 := by linarith

theorem coupled_metric (x y z : ℝ) :
    3*((x-y)^2+(y-z)^2+(x-z)^2) =
    (2*x-y-z)^2+(2*y-x-z)^2+(2*z-x-y)^2 := by ring

theorem coupled_projection {s : ℝ}
    (p : 0.79-1.31*(0.382^2+2*0.293^2)/6 ≤ s) : 0.72 < s := by
  linarith

theorem coupled_direction (x y : ℝ) :
    (x+y)^2 ≤ 1.005*x^2+201*y^2 := by
  linarith [sq_nonneg (x-200*y)]

theorem coupled_rotation (t d k : ℝ) :
    (78-k)*(78*t^2-k*(t-d)^2)+78*k*d^2 = ((78-k)*t+k*d)^2 := by
  ring

theorem coupled_excess {e h b v w : ℝ} (p : 2*(e-4*h)=v+w)
    (q : 11.55*b ≤ v) (r : -10.61*b ≤ w) :
    4*h+0.47*b ≤ e := by linarith

theorem coupled_count {u : ℝ} (p : u < 2.223) :
    3*u < 10*0.7 ∧ u < 4*0.7 := by constructor <;> linarith

theorem coupled_exterior {s : ℝ}
    (p : s^2 ≤ 4*(5.155502-4*0.445-0.70)*3.3808) :
    s < 6.016 := by nlinarith

/-- Part XXXI. Depth of the regular tail and the price of cutting. -/
theorem strip_choice {n w : ℝ} (p : 61 ≤ n) (h : 0.037*n ≤ w) :
    2.223 < w := by linarith

theorem strip_period {x : ℝ} (l : 4*0.958*(1-0.31^2/2) ≤ x)
    (u : x ≤ 4*1.042) : 13 < x^2 ∧ x^2 < 19 := by
  constructor <;> nlinarith

theorem strip_norm {r a : ℝ} (p : r ≤ 0.038)
    (h : a ≤ 2.26*(r+0.49*a/2)) : a < 0.2 := by linarith

theorem strip_contract {a : ℝ} (h : a ≤ 0.2)
    (v : a ≤ 2.26*(0.038+a^2/2)) : a < 0.097 := by
  by_contra! k
  nlinarith [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr h)]

theorem strip_average {x y : ℝ} (p : x ≤ 0.0096)
    (h : 22*y ≤ (172+150*0.114)*x) : y < 0.086 := by linarith

theorem strip_difference (a b c d : ℝ) :
    (a-b)-(c-d) = (a-c)-(b-d) := by ring

theorem strip_cost {e c y z m : ℝ}
    (p : e ≤ 4*c+0.00001) (q : 4*c ≤ y)
    (r : e-y-z = m) (h : -0.086-0.026 ≤ m) :
    z < 0.113 := by linarith

theorem strip_no_hole {d : ℤ} {w : ℝ}
    (p : 0 ≤ d) (q : 0 ≤ w) (r : 0.445*(d : ℝ)+w < 0.113) : d = 0 := by
  by_contra h
  have k : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  linarith

theorem strip_step {x y z t a f c h m n : ℝ}
    (r : x-y-z = t) (p : x ≤ 4*c+h) (q : 4*c+f ≤ y)
    (s : a ≤ z) (b : -t ≤ 82*m+20*n) :
    f+a ≤ h+82*m+20*n := by linarith

theorem strip_near {x y : ℝ} (p : 0 ≤ x)
    (q : y ≤ (172+270*0.114)*0.4*x) : y ≤ 82*x := by linarith

theorem strip_induction {v c : ℝ} (p : 0 ≤ c)
    (q : v ≤ (82/6600*(5/4)^7 + 20/1000000*(55/4)^4)*c) :
    v ≤ c := by linarith

/-- Part XXXII. The shallow squared-length condition and finite films. -/
theorem shallow_contact {u w v : ℝ} (h : 0.13 ≤ u) (r : v < 0.113)
    (p : u ≤ w+v) : 0.017 < w := by linarith

theorem shallow_length {r : ℝ} (h : (r-1)^2 ≤ 1/2500) :
    0.98 ≤ r ∧ r ≤ 1.02 := by
  constructor <;> linarith [sq_nonneg (r-0.98), sq_nonneg (r-1.02)]

theorem shallow_charge {q w : ℝ} (h : q ≤ 1/2500)
    (p : 0.98^8 * w ≤ 36*q) : w < 0.017 := by linarith

theorem shallow_primitive {q : ℝ} (h : q ≤ 8*0.00466*0.00548) :
    q < 1/2500 := by linarith

theorem shallow_pack {k : ℕ}
    (h : (k : ℝ)*3.14159*0.4275^2 ≤ 4*(8000+0.855)) :
    k ≤ 55740 := by
  have e : (k : ℝ) < 55741 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast e)

theorem shallow_lower {h c f t : ℝ} (p : c = h ∨ f ≤ c+t) :
    min h (f-t) ≤ c := by
  rcases p with rfl | r
  · exact min_le_left _ _
  · exact le_trans (min_le_right _ _) (by linarith)


/-- Part XXXIII. Short pairs within depth fourteen. -/
theorem probe_lengths {r : ℝ} (h : (r-1)^2 ≤ 0.001) :
    0.968 < r ∧ r < 1.032 := by
  constructor <;> linarith [sq_nonneg (r-0.968), sq_nonneg (r-1.032)]

theorem probe_charge {u q : ℝ} (h : q ≤ 0.001)
    (p : 0.968^8*u ≤ 36*q) : u < 0.047 := by linarith

theorem probe_ripple (a b : ℝ) : 4*a*b ≤ (a+b)^2 := by
  linarith [sq_nonneg (a-b)]

theorem probe_centre {x y : ℝ} (r : y ≤ 0.53)
    (h : x ≤ y/2+0.867/2) : x < 0.70 := by linarith

theorem probe_contraction {x : ℝ}
    (p : x ≤ 0.03163 + 2.49*0.49*x/2)
    (q : x ≤ 0.03163 + 1.73*x^2) : x < 0.034 := by
  have h : x ≤ 0.082 := by linarith
  by_contra! k
  linarith [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr h)]

theorem probe_short {x y z : ℝ} (h : 0 ≤ x) (p : x ≤ 0.034)
    (q : y ≤ 1.383*x) (r : z^2 ≤ 0.84*x^2) :
    y < 0.048 ∧ z < 0.032 := by
  constructor
  · linarith
  · nlinarith

theorem probe_insert {w : ℝ}
    (h : 0.968^8*w ≤ 36*(0.034*(1.123+1.30*0.032/2))^2) :
    0.047+w < 0.13 := by linarith

theorem probe_delete {e f g l : ℝ} (h : 0.055 ≤ g) (p : l ≤ 0.035005)
    (r : g-l ≤ e-f) : f + 0.00001 < e := by linarith

theorem probe_gap {q a b : ℝ} (h : q ≤ 0.0143+b+0.0083*a)
    (p : a ≤ 0.00713) (r : b ≤ 0.00317) (u : 0 ≤ q) :
    q^2 < 0.00031 := by
  have v : q ≤ 0.01753 := by linarith
  nlinarith

/-- Part XXXIV. Cost of a cut and the depth budget. -/
theorem probe_vertical {x y : ℝ}
    (q : x^2 + y^2 ≤ 0.867*22.13) :
    1.415*1.042*0.083*(x+y) < 22.13-0.53-24*0.867 := by
  have k : (x+y)^2 ≤ 2*0.867*22.13 := by linarith [sq_nonneg (x-y)]
  have b : x+y < 6.2 := by nlinarith [sq_nonneg (x+y-6.2)]
  linarith

theorem probe_derivative {v : ℝ} (h : 0 ≤ v) :
    1 + 2.083*v ≤ (1+1.042*v)^2 := by nlinarith

theorem probe_seam_price {b w j : ℝ} (p : 0 ≤ w)
    (r : 9*j ≤ 280*b)
    (s : 36*(1-2.26*0.075)^2*b ≤ 1.083^8*w) :
    j ≤ 2.4*w := by linarith

theorem probe_displacement {s w : ℝ} (p : 112*s^2 ≤ 2.4*w)
    (r : w ≤ 0.13) : s < 0.053 := by nlinarith

theorem probe_cut_cost {t w : ℝ} (h : t ≤ 2.4*w+0.05) (p : w ≤ 0.13) :
    t < 0.445 := by linarith

theorem probe_budget {u w t : ℝ} (p : u ≤ 2.4*w+0.05)
    (q : t ≤ u) : 2.4*t+(t-0.05) ≤ 2.4*(u+w) := by linarith

theorem probe_two_slabs {u w : ℝ} (p : 0.445 ≤ u) (q : w ≤ 2*0.13) :
    w ≤ u := by linarith

/-- Part XXXV. The simultaneous comparison at a variable depth. -/
theorem probe_mean {h j x : ℝ} (p : h ≤ 2.64*0.068*x)
    (r : j ≤ 112*h+150*0.114*0.35*x) (q : 0 ≤ x) : j ≤ 27*x := by
  linarith

theorem probe_recurrence {f t e v w : ℝ} (p : f+t ≤ e+v+w)
    {a b : ℝ} (q : v ≤ 27*a) (r : w ≤ 10*b) :
    f+t ≤ e+27*a+10*b := by linarith

theorem probe_scale {p a : ℝ} (q : 18150 ≤ p) (r : 0.7*p ≤ a) :
    12705 ≤ a := by linarith

theorem probe_coefficient {t u : ℝ} (h : 0 ≤ u)
    (p : t ≤ (6.2/900*(10/7)^7+6/10000*6^4)*u) : t ≤ u := by linarith

theorem probe_alternative {h f t c : ℝ} (p : c ≤ h) (r : f ≤ c+t)
    (q : h+t < f) : False := by linarith

/-- Count faces even when deleting the top splits the graph. -/
theorem probe_faces {v n m j f g : ℤ}
    (p : 1 ≤ j) (q : f ≤ 2*(v-n)-8-3*(j-1)+(j-1))
    (r : 2*v-4-m ≤ (m-4)+f+g) : 2*n+8-2*m ≤ g := by omega

theorem probe_area_cost {a r : ℝ} (p : 0.88 ≤ r) (q : r ≤ 1)
    (s : 4*(4-r^2)*a^2 ≤ (2-r^2)^2) : a < 0.35 := by
  have l : (0.88:ℝ)^2 ≤ r^2 := by nlinarith
  have h : r^2 ≤ 1 := by nlinarith
  by_contra! t
  have b : 0.35^2 ≤ a^2 := by nlinarith
  have u : 4*(4-r^2)*0.35^2 ≤ 4*(4-r^2)*a^2 :=
    mul_le_mul_of_nonneg_left b (by linarith)
  nlinarith [(show 0 ≤ (r^2-0.88^2)*(1-r^2) from
    mul_nonneg (by linarith) (by linarith))]

theorem probe_count_gap {f u h x : ℝ}
    (p : 0 < 0.433*f-4*h)
    (q : 0.35^2*6*f*u/36 < (0.433*f-4*h)^2)
    (s : x^2 ≤ 0.35^2*6*f*u/36) : 4*h < 0.433*f-x := by
  by_contra! t
  have b : 0.433*f-4*h ≤ x := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ x+(0.433*f-4*h) by linarith)]


/-- Part XXXVI. Four-row rotations and a distinction between expansion and
compression in the long chords. -/
theorem rim_absorb {x y : ℝ} (p : y < 0.54)
    (q : x ≤ y + max (x - 0.54) 0) : x ≤ y := by
  rcases le_total (x-0.54) 0 with h | h
  · rwa [max_eq_right h, add_zero] at q
  · rw [max_eq_left h] at q
    linarith

theorem rim_rotations {x y : ℝ} (p : y ≤ 0.502685)
    (q : x ≤ y + max (x - 0.54) 0) : x < 0.505 := by
  have r := rim_absorb (by linarith : y < 0.54) q
  linarith

theorem rim_metric {a b c d t : ℝ}
    (p : a+b+ c+d ≤ 0.75) (q : t ≥ 0.755 - 0.11*(a+b+c+d)) :
    t > 0.672 := by linarith

theorem rim_altitude {p q a b : ℝ}
    (h : p + q ≤ 1.50) (x : a + 0.09*p ≥ 0.727)
    (y : b + 0.09*q ≥ 0.727) : 0.76*1.733 < a+b := by linarith

theorem rim_turn_case {r a : ℝ}
    (p : 0 ≤ r) (q : r*(1-0.408^2/2) ≤ a) :
    (78-17.5)*r ≤ 78*a := by linarith

theorem rim_horizontal_pair {s p q : ℝ}
    (a : p ≥ -175*s^2) (b : q ≥ -90*s^2) : p+q ≥ -2*133*s^2 := by
  linarith [sq_nonneg s]

theorem rim_expansion_credit {x y t u : ℝ}
    (l : 0 ≤ t) (r : t < 1) (b : |x|+y ≤ u) :
    t*x^2 - t/(1-t)*y^2 ≤ u^2 := by
  have p : |x| ≤ u-y := by linarith
  have q : x^2 ≤ (u-y)^2 := by
    rw [← sq_abs x]
    nlinarith [abs_nonneg x]
  have v := mul_le_mul_of_nonneg_left q l
  have s : t*(u-y)^2 - t/(1-t)*y^2 ≤ u^2 := by
    rw [div_mul_eq_mul_div]
    have f : 0 < 1-t := by linarith
    rw [sub_le_comm, le_div_iff₀ f]
    nlinarith [sq_nonneg ((1-t)*u + t*y)]
  linarith

theorem rim_first_shift {x y : ℝ} (h : 0 ≤ x) (g : 0 ≤ y) :
    2.45*x-5.4*y ≤ 4*80/81*(0.84*0.747*x-5.25*0.254*y) := by
  linarith

theorem rim_patch {a b c d : ℝ} (s : a+b ≥ 0.52*d)
    (p : c ≥ -0.22*d) : a+b+c ≥ 2*0.15*d := by linarith

/-- Part XXXVII. The cost of a fivefold vertex and the boundary test. -/
theorem rim_five {a u : ℝ} (h : 1.047 ≤ a)
    (t : a ≤ 0.95*u + 5*0.023) : 0.98 < u := by linarith

theorem rim_two_five {a b u : ℝ} (h : 0.98 < a)
    (q : 0.98 < b) (p : a+b ≤ u+0.445) : 1.50 < u := by linarith

theorem rim_two_lifts {a b s : ℝ} (q : 4 ≤ a+b)
    (t : a^2+b^2+2 ≤ s) : 10 ≤ s := by
  nlinarith [sq_nonneg (a-b)]

theorem rim_arms {s w : ℝ} (p : 10 ≤ s)
    (q : 0.56*(s-8)-8*0.011 ≤ w) : 1.50 < 0.98+w := by linarith

theorem rim_pair_count {v b f : ℤ} (q : b ≥ 0)
    (h : v+b = f) (s : f ≤ 1) : v ≤ 1 ∧ (v = 1 → b = 0) := by omega

theorem rim_disk {u l k : ℤ} (p : u ≤ 0)
    (q : l ≤ 1) (r : k ≤ 4) : u+l+k < 6 := by omega

theorem rim_tip {x u : ℝ} (h : 1.047 ≤ x)
    (p : x ≤ 0.457542*u + 0.532925) : 1.12 < u := by linarith

theorem rim_exterior {s r : ℝ}
    (u : r ≤ 5.155502 - 4*0.445 - 1.12) (p : s^2 ≤ 4*r*3.3808) :
    s < 5.523 := by nlinarith


/-- Part XXXVIII. Quadratic bounds for changes of rank. -/
theorem period_rank {x y : ℝ} :
    (x+y)^2 ≤ 1.16*x^2 + (1+1/0.16)*y^2 := by
  nlinarith [sq_nonneg (0.16*x-y)]

theorem period_tail_rank {x y : ℝ} :
    (x+y)^2 ≤ 2*x^2 + 2*y^2 := by
  nlinarith [sq_nonneg (x-y)]

theorem period_trace {r : ℝ} (hr : 60 ≤ r) :
    1.767*r/6 + 3*0.007 + 6/4 < 0.320*r := by linarith

theorem period_covariance {x y : ℝ} (p : 0 ≤ x) (q : x ≤ y) (r : y ≤ 1) :
    (x*(1-y))^2 ≤ x*(1-x)*(y*(1-y)) := by
  have h := mul_nonneg (mul_nonneg p (sub_nonneg.mpr r)) (sub_nonneg.mpr q)
  nlinarith

theorem period_weights {w t : ℝ} (a : 0 ≤ w) (b : w ≤ 1)
    (c : w ≤ t) : w^2 ≤ t := by nlinarith

theorem period_shear {k m : ℝ} (p : |k| ≤ m) :
    0.221*m-0.181*m-0.020*|k|-0.022*k+0.038*|k|-0.011*|k| ≥ 2*0.012*m := by
  linarith [le_abs_self k, abs_nonneg k]

theorem period_pair {n t : ℝ} (p : 0 ≤ n) (q : n ≤ t) :
    (1.992-0.040-1.800-0.276-0.016-0.098-0.753)*n+
    (1.992-0.550)*t ≥ 2*0.11*(n+t) := by linarith

theorem period_unit {b : ℝ} (p : 0 ≤ b) :
    (70-15.367-12.624-39.380)*b ≥ 2*1.301*b := by linarith

theorem period_finite {b m n t : ℝ}
    (u : 0 ≤ n) (v : n ≤ t) :
    1.301*b+0.012*m+0.11*(n+t)-(0.001*b+0.002*m+0.050*n+0.002*t) ≥
    1.30*b+0.010*m+0.08*(n+t) := by linarith

/-- Part XXXIX. The exterior path and the loss at an incomplete row. -/
theorem period_flanks {s r v x : ℝ} (p : 0 < s) (q : s ≤ 1.02)
    (a : 1.72 ≤ r) (b : |v| ≤ 1.02) (h : 2*s*x = r^2-v^2) :
    0.94 < x := by
  have w := abs_le.mp b
  by_contra! y
  nlinarith [mul_le_mul_of_nonneg_left y p.le, w.1, w.2]

theorem period_patch {r d x : ℝ} (p : 16 ≤ r) (q : d ≤ 2*r)
    (t : x^2 ≤ 2*d*0.867) : |x| < r/2 := by
  by_contra! h
  have z := pow_le_pow_left₀ (by linarith : 0 ≤ r/2) h 2
  rw [sq_abs] at z
  nlinarith

theorem period_caps {m : ℝ} (p : 0 ≤ m) :
    (0.221-0.1741-0.0341-0.0013)*m ≥ 2*0.005*m := by linarith

theorem period_terrace {m e c h : ℝ} (p : 2 ≤ m)
    (q : h+0.005*m ≤ e) (u : c ≤ h) (v : e ≤ c+0.009) : False := by linarith

/-- Part XL. Empty faces and winding walks. -/
theorem period_six {t : ℝ} (p : 2*3.14159 ≤ 5*1.136+t) :
    0.60 < t := by linarith

theorem period_arm {x y z : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (r : 0 ≤ z) :
    -2.08*x-1.73*y+0.98*1.35*(0.52*(x+y)+0.72*(x+2*y+z)) ≥
    -0.44*x := by linarith

theorem period_centroid {x y : ℝ} (p : 0.939-0.04*0.44/3 ≤ x)
    (q : x ≤ 1.10) (r : |y| ≤ 0.22) :
    0.933^2 < x^2+y^2 ∧ x^2+y^2 < 1.13^2 := by
  have s := abs_le.mp r
  constructor
  · nlinarith [sq_nonneg y]
  · nlinarith [s.1, s.2]

theorem period_winding {a b c d k : ℤ} (p : 0 ≤ a) (q : 0 ≤ b)
    (r : 0 ≤ c) (s : 0 ≤ d) (t : 0 ≤ k) (u : a+c = b+d)
    (v : a+b+3*c+3*d+4*k ≤ 2) :
    c = 0 ∧ d = 0 ∧ k = 0 ∧ a = b ∧ a ≤ 1 := by omega

theorem period_obstruction {p h m : ℤ} (q : p ≤ h) (r : h ≤ m)
    (s : m ≤ p+1) : h = p ∨ h = p+1 := by omega

theorem period_omitted {m k a : ℝ} (p : |k| ≤ m)
    (r : 2*a = m+k) :
    3*a ≤ 2*m+|k| ∧ (2*1.02+0.02)*a ≤ 2*1.02*m+0.02*|k| := by
  constructor <;> linarith [le_abs_self k]


/-- Part XLI. Ellipse clearance and the two cones. -/
theorem roof_reflect {u v d r : ℝ} (a : r^2*d^2 < 4*u*v) :
    d^2*(1+r^2) < d^2-(u-v)^2+(u+v)^2 := by linarith

theorem roof_compact {e r : ℝ} (h : 2*e < (1-e)*r^2) :
    1+e < (1-e)*(1+r^2) := by linarith

theorem roof_spacing {n a s : ℝ} (h : 1 ≤ n) (f : a ≤ n/2)
    (p : s ≤ 1.7322) (q : 0 ≤ a) :
    s*a-0.35*(a+2*(n-1)) ≤ 0.696 := by
  linarith [mul_le_mul_of_nonneg_right p q]

theorem roof_cone {c q t s u v r : ℝ}
    (h : (s*q^2-t^2/s+r*(1+v^2))/2 + u*t < c*q)
    (g : (r-1/(2*s))*v*t ≤ u*t) :
    r*(1+2*t*v+v^2)/2 < c*q-s*q^2/2+t*(t+v)/(2*s) := by
  have w : t*(t+v)/(2*s) = (t^2/s)/2+1/(2*s)*v*t := by ring
  rw [w]
  linarith

theorem roof_project {a b e h d : ℝ} (p : 0 < d) (q : d ≤ h)
    (u : a ≤ 1+e) (v : (1-e)*(1+d^2)-a-(1+e)*d^2 ≤ b) :
    d*(1+e)-2*e*(1+d^2)*h ≤ d*a+h*b := by
  linarith [mul_le_mul_of_nonneg_left v (p.le.trans q),
    mul_le_mul_of_nonneg_left u (sub_nonneg.mpr q)]

theorem roof_narrow :
    (1+0.0335-2*0.0335*(1+0.8^2)*1.5/0.8)/1.0167 -
       2*0.7*(0.116+0.173*0.25/0.75) > (0.57 : ℝ) := by norm_num

theorem roof_wide :
    (1+5/3*0.0404-2*(5/3*0.0404)*(1+0.335^2)*0.61/0.335)/1.0332 -
       2*0.275*(0.229+0.297*0.2/0.8) > (0.60 : ℝ) := by norm_num

/-- Part XLII. Gaps and the balance in doubled units. -/
theorem roof_path {j k t : ℤ} (a : 0 ≤ j) (b : 0 ≤ k)
    (h : t = max 0 (1+(j-2-2*k)/5)) :
    j < 2+2*k+5*t ∧ (t = 0 ∨ (0 < t ∧ t < j)) := by omega

theorem roof_gap {j k t a b : ℝ} (u : 0.5+2.5*(k+t) ≤ a)
    (v : 0.5+2.5*t ≤ b) (w : a+1+b ≤ j+k/2) :
    2+2*k+5*t ≤ j := by linarith

theorem roof_stress {m t d : ℝ} (p : 2*d = m-t) (h : 0 ≤ t) :
    2*0.247*(1.02*4*0.02*d+0.02*4*1.02*d)+0.02*t ≤
      2*0.247*(1.02*2*0.02*m+0.02*2*1.02*m) := by linarith

theorem roof_two {m t d : ℝ} (p : d = m-t) (q : 0 ≤ t) (h : 0 ≤ m) :
    2*(2*1.06091/64-1.061^2/4096)*(d+t)-25.48*0.0202/256*d ≥
    0.0637*m := by linarith

theorem roof_three {m t d : ℝ} (p : m-t ≤ d) (q : 0 ≤ t) (h : 0 ≤ m) :
    (2*1.06091/729-1.061^2/729^2)*(2*d+3*t)-0.866/729*d ≥
    0.0046*m := by linarith

theorem roof_first {b m : ℝ} (p : 0 ≤ b) (q : 0 ≤ m) :
    (70-19.031-9.216-29.238)*b+(0.996-0.499-0.076-0.019-0.046-0.314)*m ≥
    2*(6*b+0.020*m) := by linarith

theorem roof_second {b m : ℝ} (p : 0 ≤ b) (q : 0 ≤ m) :
    (70-15.367-12.624-41.241)*b+
    (0.996+0.0637+0.0046-0.508-0.127-0.016-0.111-0.290)*m ≥
    2*(0.38*b+0.006*m) := by linarith

/-- Part XLIII. Boundary walks. -/
theorem roof_disk {a n : ℤ} (p : 1 ≤ a) (q : 6 ≤ 3-a+(n-1))
    (v : n ≤ 5) : n = 5 ∧ a = 1 := by omega

theorem roof_noeast {p h a b c : ℤ} (u : 3 ≤ p) (v : h ≤ p+5)
    (f : 2*p = h-2*a-2*b-3*c) (x : 1 ≤ a) (y : 1 ≤ b)
    (z : 1 ≤ c) : False := by omega

theorem roof_turns {a b c d : ℤ} (q : 4 ≤ a) (r : 1 ≤ c)
    (s : 0 ≤ d) (t : a+c = b+d) :
    12 ≤ a+b+3*c+3*d := by omega

theorem roof_cut {h p n q : ℤ} (a : 6 ≤ n) (b : p ≤ q)
    (u : q+n ≤ h) : p+6 ≤ h := by omega


/-- Part XLIV. Two primitives and angular averaging. -/
theorem corner_average {x y z : ℝ} (p : x ≤ y+z) :
    x+(y+z)/2 ≤ 0.75*(x+y+z) := by linarith

theorem corner_cancel {x a b c : ℝ} (q : x = a+b+c) :
    ((x-a)+(x-b)+(x-c))/3 = (2/3)*x := by linarith

theorem corner_shift {x y d : ℝ} (p : 0 ≤ x) (q : 0 ≤ y)
    (r : x ≤ d) (s : y ≤ d) : (x-y)^2 ≤ d*|x-y| := by
  have h : |x-y| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
  have k := mul_le_mul_of_nonneg_right h (abs_nonneg (x-y))
  rwa [← sq, sq_abs] at k

theorem corner_two {x : ℝ} (p : -1 ≤ x) (q : x ≤ 1) :
    0 ≤ 1-(0.30*x+0.70*(2*x^2-1)) ∧
    1-(0.30*x+0.70*(2*x^2-1)) ≤ 3.10*(1-x) := by
  constructor <;> nlinarith [sq_nonneg (1-x)]

theorem corner_harmonic {c s x y : ℝ} (h : x^2+y^2 = 1) :
    c*y-((s*(x^2-y^2)+2*c*x*y)-s)/2 =
    c*y*(1-x)+s*y^2 := by
  linarith [congrArg (fun z : ℝ => s*z) h]

theorem corner_primitives {a b c d : ℝ} (p : a^2+b^2 ≤ 1.87^2)
    (q : c^2+d^2 = 1) : |a*c+b*d| ≤ 1.87 := by
  have j : (a*c+b*d)^2+(a*d-b*c)^2 = (a^2+b^2)*(c^2+d^2) := by ring
  rw [q, mul_one] at j
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a*d-b*c)],
                    by nlinarith [sq_nonneg (a*d-b*c)]⟩

theorem corner_cauchy {x y : ℝ} :
    (2.31*x+0.023*y)^2 ≤ 0.919*(5.87*x^2+0.060*y^2) := by
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x-y)]

theorem corner_halfplane {u v t : ℝ} (p : 0.088 ≤ u) (q : 0 ≤ t)
    (h : v ≤ 0.392) (a : 0.381^2*(1+v^2) < 4*u*(u+v)) :
    0.381^2*(1+v^2+2*v*t) < 4*u*(u+v+t) := by
  linarith [mul_le_mul_of_nonneg_right p q, mul_le_mul_of_nonneg_right h q]

theorem corner_chord :
    (1+5/3*0.0404-2*(5/3*0.0404)*(1+0.392^2)*0.48/0.392)/1.0332 -
       2*0.088*(0.302+0.302*0.19/0.81) > (0.78 : ℝ) := by norm_num

theorem corner_cone :
    (1+5/3*0.0404-2*(5/3*0.0404)*(1+0.428^2)*0.743/0.428)/1.0332 -
       2*0.315*(0.230+0.290*0.212/0.788) > (0.57 : ℝ) := by norm_num

/-- Part XLV. Costs and the finite graph. -/
theorem corner_slope {j k m a : ℤ} (p : 1+k+m ≤ a) (q : a ≤ j-1-2*m) :
    1 ≤ j-1-k-3*m := by omega

theorem corner_depth {m r : ℤ} (q : r+m ≤ 3) : r ≤ 3-m := by omega

theorem corner_telescope {n : ℕ} (u v z : Fin n → ℝ)
    (e : ∀ i, u i ≤ v i + z i)
    (p : ∑ i, z i = 0) : ∑ i, u i ≤ ∑ i, v i := by
  have h : ∑ i, u i ≤ ∑ i, (v i+z i) :=
    Finset.sum_le_sum (fun i _ => e i)
  rwa [Finset.sum_add_distrib, p, add_zero] at h

theorem corner_first {b m : ℝ} (p : 0 ≤ b) :
    (70-23.928-12.624-30.720)*b+(0.996-0.127-0.348-0.016-0.087-0.392)*m ≥
    2*(1.36*b+0.013*m) := by linarith

theorem corner_second {b m : ℝ} (p : 0 ≤ b) (q : 0 ≤ m) :
    (70-23.928-12.624-31.533)*b+(0.996-0.127-0.348-0.016-0.096-0.388)*m ≥
    2*(0.95*b+0.010*m) := by linarith

theorem corner_full {b : ℝ} (p : 0 ≤ b) (v : ℝ) (q : v ≤ 21.94) :
    (70-11-11.06-v)*b ≥ 2*13*b := by
  linarith [mul_le_mul_of_nonneg_right q p]

/-- Part XLVI. Corners and boundary turns. -/
theorem corner_insertion {a b : ℝ} (p : 3.40 < a) (q : b ≤ 3.385) :
    0.009 < a-b := by linarith

theorem corner_perimeter {n a b : ℤ} (p : 7 ≤ n) (q : n ≤ 10)
    (r : 0 ≤ a) (s : 0 ≤ b) (t : 2*a ≤ n) :
    6506*a+816*(n-a-b)-5456*b-80*max 0 (2*a-2*b) ≤ 35810 := by omega

theorem corner_winding {a b c d : ℤ} (q : 3 ≤ a) (r : 1 ≤ c)
    (s : 0 ≤ d) (t : a+c = b+d) :
    10 ≤ a+b+3*c+3*d := by omega

theorem corner_exclude {m e c h : ℝ} (p : 2 ≤ m)
    (q : h+0.010*m ≤ e) (u : c ≤ h) (v : e ≤ c+0.009) : False := by linarith

/-- Part XLVII. Deleting one site and moving the other. -/
theorem relocate_identity (a b c d r : ℝ) :
    ((r+a+b-c)+(r+b+a-d))/2 = r+((2*a-c)+(2*b-d))/2 := by ring

theorem relocate_shift (r c : ℝ) :
    r^2+0.11^2-0.11*(2*r*c) =
      (1-0.11)*r^2+0.11*(r^2+1-2*r*c)-0.11*(1-0.11) := by ring

theorem relocate_images {a b c d : ℝ}
    (p : 0 ≤ 3*a+2*b-2*c-2*d) :
    a/2+b ≤ 2*a+2*b-c-d := by linarith

theorem relocate_disk (r t : ℝ) :
    2*r*t-(r^2+t^2-1/4) = 1/4-(t-r)^2 := by ring

theorem relocate_force {v : ℝ}
    (p : 0.00003*v ≤ 0.00001+10500*0.00003^2) :
    0.11*v < 0.072 := by linarith

theorem relocate_force_fine {v : ℝ}
    (p : 0.000003*v ≤ 0.0000001+10500*0.000003^2) :
    0.11*v < 0.008 := by linarith

theorem relocate_tangent {a b c h : ℝ}
    (p : a+c*(0.11^2-0.11*h) ≤ b) :
    2*a-b-0.11*h*c ≤ a-0.11^2*c := by linarith

theorem relocate_half {a b x y : ℝ}
    (p : a ≤ x) (q : b ≤ y) : (a+b)/2 ≤ (x+y)/2 := by linarith

theorem relocate_gap {x y i j d : ℝ} (p : i ≤ x)
    (q : y ≤ j+1) (h : d < y-x) : d-1 < j-i := by linarith

theorem relocate_chord {x a b : ℝ} (p : a ≤ x) (q : x ≤ b) :
    0 ≤ (x-a)*(b-x) ∧ (x-a)*(b-x) ≤ (b-a)^2/4 := by
  constructor
  · exact mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr q)
  · nlinarith [sq_nonneg (2*x-a-b)]

theorem relocate_decrease {x y a b : ℝ}
    (p : 0 ≤ b) (r : x ≤ y) (t : a ≤ 2*b*x) :
    y*(a-b*y) ≤ x*(a-b*x) := by
  have h : a ≤ b*(x+y) := by nlinarith [mul_le_mul_of_nonneg_left r p]
  nlinarith [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr h)]

theorem relocate_pair {x y b : ℝ} (p : (x+y)/2 ≤ b) :
    x ≤ b ∨ y ≤ b := by
  by_cases h : x ≤ b
  · exact Or.inl h
  · exact Or.inr (by linarith)

theorem relocate_period : (3.365:ℝ)+0.008+0.00001 < 3.38212 ∧
    (3.265:ℝ)+0.072+0.00001 < 3.38212 := by norm_num

theorem relocate_finite : (1.994:ℝ)+0.008+0.00001 < 2+127/4608 ∧
    (1.878:ℝ)+0.072+0.00001 < 2+127/4608 := by norm_num

theorem relocate_count {k m : ℕ} (p : m ≤ 2*k) : (m+1)/2 ≤ k := by omega

theorem relocate_cut {a b c : ℝ} (p : a-c ≤ 0.00001)
    (q : c ≤ b) (r : 0.00001 < a-b) : False := by linarith

/-- Part XLVIII. Seven deletion trials, degree reduction and short walks. -/
theorem coord_spoke (x y f : ℝ) :
    x+2*(x-y)+f = 3*x-2*y+f := by ring

theorem coord_outer (x y z u v k : ℝ)
    (a : x-k*(u+v) ≤ y) (b : x-k*(u-v) ≤ z) :
    3*x-y-z ≤ x+2*k*u := by linarith

theorem coord_rim (x y z a b p q : ℝ) (h : a ≤ y) (i : a ≤ z)
    (j : p ≤ 0) (k : 0.85 ≤ b) (m : 4*x-2*a+0.85*0.04*p ≤ q) :
    4*x-y-z+0.04*p*b ≤ q := by
  linarith [mul_le_mul_of_nonpos_right k j]

theorem coord_shifts (x y : ℝ) :
    2*x^2+2*y^2-(x-y)^2 = (x+y)^2 := by ring

theorem coord_correction (x y z w : ℝ) :
    (x-w)-((x-y)+(x-z)) = y+z-w-x := by ring

theorem coord_distant {x y z p : ℝ} (a : 0 ≤ p)
    (b : y ≤ 6*z) (c : 3*x-p*y ≤ 0) : x ≤ 2*p*z := by
  linarith [mul_le_mul_of_nonneg_left b a]

theorem coord_force {s f : ℝ} (a : 0.868 ≤ s)
    (b : 0 ≤ f) (c : 0.11*s*f < 0.072) : 0.04*f < 0.031 := by
  linarith [mul_le_mul_of_nonneg_right a b]

theorem coord_periodic : (5.277:ℝ)+1.036-3.66+0.530+0.1+0.031+0.06 <
    3.38212 := by norm_num

theorem coord_finite : (5.460:ℝ)+1.006-5.16+0.635+0.031+0.055 <
    2+127/4608 := by norm_num

theorem coord_wedge {x y a b : ℝ} (h : 0 ≤ y) (i : 2*a ≤ 1+x)
    (j : x ≤ 1) (k : b = x^2+1-2*x*a) : b ≤ 2-2*a+y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr j) (sub_nonneg.mpr i)]

theorem coord_angles {a b d : ℝ} (h : a < b) (i : 2 ≤ d)
    (j : 5*a+2*b = 360) : 360 ≤ (7-d)*a+d*b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr i) (sub_nonneg.mpr h.le)]

theorem coord_fan_seven {t x : ℝ} (h : 3.141592 ≤ t)
    (i : t/3 ≤ 0.89*x+7*0.021) : 1.01 < x := by linarith

theorem coord_fan_large {t x d : ℝ} (h : 3.141592 ≤ t)
    (i : (d-6)*t/3 ≤ 0.35*x+d*0.14) (j : 8 ≤ d) :
    1.01*(d-6)+0.62*(d-7) < x := by
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ d-6 by linarith)]

theorem coord_fan_short {t x d : ℝ} (h : 3.141592 ≤ t)
    (i : (d-6)*t/3 ≤ 0.38*x+d*0.061) (j : 7 ≤ d) :
    1.63*(d-6) < x := by
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ d-6 by linarith)]

theorem coord_budget {e m u s t q : ℝ} (a : 0.445*m+u ≤ e)
    (b : 1.01*s+0.62*t ≤ 2*u) (c : q ≤ s) :
    0.445*(m+q)+0.1*u+0.0095*s+0.279*t ≤ e := by linarith

theorem coord_cut (n e p : ℝ) :
    (6*n-2*e-2*p)/2 = 3*n-e-p := by ring

theorem coord_discount {w d : ℝ} (a : 0 ≤ d) (b : w+0.14*d ≤ 2.51146710)
    (c : d ≤ 1) : d+w < 3.38212-0.00001 ∧ 0 ≤ 0.14*d := by
  constructor <;> linarith

theorem coord_discount_two {w d : ℝ} (b : w+0.0555*d ≤ 1.48546710)
    (c : d ≤ 2) : d+w < 3.38212-0.00001 := by linarith

theorem coord_tip {a b : ℝ} (h : 0.836 < a) (i : 0.834 < b) :
    1.67 < a+b := by linarith

theorem coord_projection {a b c : ℕ} (h : a+3*b+4*c ≤ 4)
    (i : 1 ≤ b) : b = 1 ∧ c = 0 ∧ a ≤ 1 := by omega

/-- Part XLIX. Boundary tips and a joint comparison on two sites. -/
theorem tip_delete {d g a : ℝ} (e : g ≤ 0.00001) (c : d ≤ 3.34)
    (m : 3.38212 < a) : g+d-a < 0 := by linarith

theorem tip_pair_delete {d g a : ℝ} (e : g ≤ 0.00001) (c : d ≤ 6.76)
    (m : 3.38212 < a) : g+d-2*a < 0 := by linarith

theorem tip_winding {p h q : ℕ} (a : p ≤ q)
    (b : h ≤ p+3) (c : q+2 ≤ h) : p ≤ q ∧ q ≤ p+1 := by omega

theorem tip_balance {p h b u d : ℕ}
    (a : h = p+4) (i : 2*(h-p) = 3*b+u+d)
    (j : 1 ≤ b) (k : 2 ≤ u) (r : u+b = d) :
    b = 1 ∧ u = 2 ∧ d = 3 := by omega

theorem tip_row {d t x y q : ℝ} (a : 0.78*t ≤ d+x+y)
    (b : x ≤ 1.02*q) : 0.78*t-1.02*q-y ≤ d := by linarith

theorem tip_triangle_height {u v : ℝ}
    (a : 0.98^2 ≤ u^2+v^2) (b : v^2 ≤ (1.02/2)^2)
    (c : 0 ≤ u) : 1.673 < 2*u := by
  by_contra! h
  nlinarith [mul_nonneg (show 0 ≤ 1.673-2*u by linarith)
    (show 0 ≤ 1.673+2*u by linarith)]

theorem tip_force {v : ℝ}
    (p : 0.00003*v ≤ 0.00001+
      6*(156*1.20^2+84*1.20)*0.00003^2) :
    v < 0.40 := by linarith

theorem tip_project {x y r : ℝ} (a : 0.98 ≤ r) (b : r ≤ 1.02)
    (c : x ≤ y) : min (0.98*x) (1.02*x) ≤ r*y := by
  have h := mul_le_mul_of_nonneg_left c (show 0 ≤ r by linarith)
  rcases le_total 0 x with g | g
  · exact le_trans (min_le_left _ _) (le_trans (mul_le_mul_of_nonneg_right a g) h)
  · exact le_trans (min_le_right _ _) (le_trans (mul_le_mul_of_nonpos_right b g) h)

theorem tip_three_points (u v w : ℝ) :
    (v+w)^2 = 2*v^2-(v-u)^2+u^2+w^2+2*v*(w-u) := by ring

theorem tip_extension {d s : ℝ} (p : 1.22 ≤ d)
    (q : 2*d^2-0.308*d ≤ s) :
    2*1.22^2-0.308*1.22 ≤ s := by
  nlinarith [mul_nonneg (show 0 ≤ d-1.22 by linarith)
    (show 0 ≤ 2*(d+1.22)-0.308 by linarith)]

theorem tip_angular {p x y : ℝ} (a : p ≤ x+y) (b : y ≤ 44) (c : x ≤ 11) :
    p ≤ 55 := by linarith

theorem tip_adjust {f d u : ℝ} (p : d+0.34*f ≤ u)
    (q : -0.40 ≤ 0.98*f) : d ≤ u+0.34*0.40/0.98 := by linarith

theorem tip_negative {x d e f : ℝ} (p : x ≤ 0) (q : d ≤ e) (h : f ≤ x)
    (m : 0 ≤ e) : e*f ≤ d*x :=
  le_trans (mul_le_mul_of_nonneg_left h m) (mul_le_mul_of_nonpos_right q p)

theorem tip_norm {x y d u : ℝ} (a : d^2 ≤ x^2+y^2) (b : x^2 ≤ u) :
    d^2-u ≤ y^2 := by linarith

theorem tip_images {k d : ℝ} (p : 1 ≤ k) (q : 4*k ≤ d+1.02) :
    2.98*k ≤ d := by linarith

theorem tip_four_cases (a b c d : ℝ) (p : a ≤ 1.389031)
    (q : b ≤ 1.290345+0.157414) (r : c ≤ 1.165176+0.427265)
    (s : d ≤ 1.086274+0.562797) :
    max (max a b) (max c d) ≤ 1.649071 := by
  rw [max_le_iff, max_le_iff, max_le_iff]
  constructor <;> constructor <;> linarith

theorem tip_pair_cost : (5:ℝ)+1.649071+0.101954+0.006055 < 6.76 := by norm_num

theorem tip_ear_cost : (2.303654:ℝ)+0.736121+0.080689+0.002909+0.138776 < 3.30 := by
  norm_num

theorem tip_bridge {e a : ℝ} (h : e ≤ 3.316926) (p : 3.38212 ≤ a) :
    0.065 < a-e := by linarith

theorem tip_pore {p h : ℕ} (a : p+3 ≤ h) (b : h ≠ p+3)
    (c : h ≠ p+4) : p+5 ≤ h := by omega

/-- Part L. Window prices and comparisons at excess four. -/
theorem notch_attachment {u v : ℝ}
    (a : 73 < u) (b : 73 < v) : 360 < 4*57.42+u+v := by linarith

theorem notch_credit {d x m w t : ℝ}
    (p : 2*d ≥ 70*x + 0.996*m -
      (23.928*x + 0.348*m + 0.127*m + 12.624*x + 0.016*m +
       26.627*x + 0.063*m + 0.029*m + t))
    (q : t ≤ w*m) (r : 0 ≤ x) :
    6.8*x + (0.413-w)*m ≤ 2*d := by linarith

theorem notch_charge {q v d t : ℝ} (a : 0 ≤ q) (b : 0 ≤ t)
    (p : 6.8*t+(0.413-v)*(2*q) ≤ 2*d) (c : v ≤ 0.228) :
    0.185*q ≤ d := by
  nlinarith [mul_nonneg a (sub_nonneg.mpr c)]

theorem notch_angular {u v w s e : ℝ}
    (a : u ≤ 0.00128) (b : v ≤ 5*0.005^2/8)
    (c : w ≤ 5*0.005^2/8) (d : s ≤ 5*0.005^2/8)
    (p : e ≤ u+v+w+s) : e < 0.0014 := by linarith

theorem notch_sides (x y z : ℝ) :
    (2*x-y-z)+(2*y-z-x)+(2*z-x-y) = 0 := by ring

theorem notch_rotation (a b c u v w t : ℝ) (p : a+b+c=0) :
    a*(u-t)+b*(v-t)+c*(w-t) = a*u+b*v+c*w := by
  linarith [congrArg (fun x : ℝ => x*t) p]

theorem notch_cancel (a b c u v w : ℝ) (p : a+b+c=0) :
    a*u+b*v+c*w = -a*(v-u)-(a+b)*(w-v) := by
  linarith [congrArg (fun x : ℝ => x*w) p]

theorem notch_star (u v w x y z p q : ℝ)
    (h : u+v+w+x+y+z=0) : p+q*(u+v+w+x+y+z) = p := by rw [h]; ring

theorem notch_chord {p s e a : ℝ} (r : p ≤ s+e)
    (t : e ≤ 0.02*a) : p-0.02*a ≤ s := by linarith

theorem notch_force {v : ℝ}
    (p : 0.00007*v ≤ 0.00001+6*(156*1.20^2+84*1.20)*0.00007^2) :
    v < 0.30 := by linarith

theorem notch_range {j d : ℝ} (p : 10 ≤ j) (r : 0.78*j ≤ d + 4*1.02) :
    3.5 < d := by linarith

theorem notch_opposed {x y z : ℝ} (p : x ≤ 3.227454)
    (q : y ≤ 3.227454) (r : z ≤ 0.678213) :
    x+y+z < 7.14 := by linarith

theorem notch_one {d e a : ℝ} (p : 3.38212 < a) (c : d ≤ 3.87)
    (q : 0.555 ≤ e) : 0.00001 < e+a-d := by linarith

theorem notch_pair {d e a : ℝ} (p : 3.38212 < a) (c : d ≤ 7.54)
    (q : 0.822 ≤ e) : 0.00001 < e+2*a-d := by linarith

theorem notch_both {d e a : ℝ} (p : 3.38212 < a) (c : d ≤ 7.14)
    (q : 0.444 ≤ e) : 0.00001 < e+2*a-d := by linarith

theorem notch_low {d e a : ℝ} (p : 3.38212 < a) (c : d ≤ 3.43)
    (q : 0.216 ≤ e) : 0.00001 < e+a-d := by linarith

theorem notch_high {d e a : ℝ} (p : 3.38212 < a) (c : d ≤ 3.70)
    (q : 0.358 ≤ e) : 0.00001 < e+a-d := by linarith

theorem notch_arc {u v : ℝ} (p : u ≤ 78.5) (q : 57.42 ≤ u-v) :
    v ≤ 21.08 := by linarith

theorem notch_triangle {x y z e a : ℝ} (p : 3.38212 < a)
    (c : x ≤ 3.43) (r : y ≤ 2.32) (s : z ≤ 1.071)
    (q : 0.108 ≤ e) : 0.00001 < e+2*a-(x+y+z) := by linarith

theorem notch_pendant {d a : ℝ} (p : 3.38212 < a)
    (q : d ≤ 2.07+1+1.271268+2+0.054+0.071) :
    0.00001 < 2*a-d := by linarith

theorem notch_two_leaves {d a : ℝ} (p : 3.38212 < a)
    (q : d ≤ 2*2.07+3*0.54) : 0.00001 < 2*a-d := by linarith

theorem notch_length {h p : ℕ} (a : p+3 < h) (b : h ≠ p+4) :
    p+5 ≤ h := by omega

/-- Part LI. Clearance, detours and prices along a forward boundary. -/
theorem cone_spacing {a n x s : ℝ} (h : 2*a ≤ n)
    (p : a + (n-2)/2 ≤ x) (q : 0 ≤ s) :
    2*s*a ≤ s*x+s := by nlinarith

theorem cone_supp {x y v w : ℝ} (p : 0 ≤ x) (q : 0 ≤ y)
    (a : x/2 ≤ v) (b : y/2 ≤ w) :
    x*y ≤ 4*v*w := by
  linarith [mul_le_mul a b (by linarith : 0 ≤ y/2) (by linarith : 0 ≤ v)]

theorem cone_height (x y t : ℝ) :
    1+2*t*(y-x)+(y-x)^2 = 1-t^2+(t+y-x)^2 := by ring

theorem cone_mixed (x y t p q a b : ℝ)
    (u : p*a=x) (v : q*b=y) :
    (1-(p+q)/2)*(1+2*t*(y-x)+(y-x)^2)
    + (p*(1+2*t*(y-x+a)+(y-x+a)^2-a^2)
    + q*(1+2*t*(y-x-b)+(y-x-b)^2-b^2))/2 = 1+t*(y-x) := by
  linarith [congrArg (fun z : ℝ => z*(t+y-x)) u,
            congrArg (fun z : ℝ => z*(t+y-x)) v]

theorem cone_loss (d a b r e p q : ℝ) :
    (1+e)*d - e*(p*a+q*b) + r =
    (1+e)*(d-(p*a+q*b)/2) + (1-e)*(p*a+q*b)/2 + r := by ring

theorem cone_span {n j k t : ℕ}
    (a : 1+(k+t-1)/2 ≤ n) (b : n+t+(t-1)/2 ≤ j)
    : 1+t+(k+t-1)/2+(t-1)/2 ≤ j := by omega

theorem cone_skip {j m i u : ℕ} (p : m+1 ≤ j) (q : u ≤ m)
    (r : i=j-m) : 1 ≤ i ∧ i ≤ j-u := by omega

theorem cone_record {z h k m : ℤ} (q : z-m ≤ h) (a : h ≤ k) :
    z-k ≤ m := by omega

theorem cone_forced {h z d k : ℤ} (p : z-d ≤ h) (q : k < z-d) :
    k < h := by omega

theorem cone_cap {z m k : ℕ} (p : 34 ≤ z) (q : m < 14) (r : k ≤ 20) :
    k+m < z := by omega

theorem cone_telescoping {x y v w t : ℤ} (p : x+v ≤ w) (q : y+t ≤ v) :
    (x+y)+t ≤ w := by omega

theorem cone_neighbour {r : ℝ} (a : 0.855 ≤ r) (b : r ≤ 1.30) :
    r^2+1.02^2-2*0.98*0.84*r < 0.855^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

theorem cone_inward {r : ℝ} (a : 1.30 ≤ r) :
    r^2+1.02^2-2*0.98*0.84*r < (r-0.45)^2 := by linarith

theorem cone_drop {x y r s : ℝ} (p : x < 0.45*r)
    (q : y ≤ x-0.45) (h : r-1 ≤ s) : y < 0.45*s := by linarith

theorem cone_tilt {a b c j : ℝ} (p : c-a=j)
    (q : 2*(a+c) ≤ b) :
    1.567*(a+c)+0.433*j ≤ b-0.866*a := by linarith

theorem cone_refund {t : ℝ} (p : 0 ≤ t) :
    0.020*t ≤ 2*0.247*0.03*t+0.866*t/64 := by linarith

theorem cone_charge {r b : ℝ} (q : b ≤ 0.866*r) :
    b-4*r ≤ -3.134*r := by linarith

theorem cone_transfer {m : ℝ} (p : 0 ≤ m) :
    0.127*0.0151125*m ≤ 0.096*0.0202*m := by linarith

theorem cone_free {x m d : ℝ} (a : 0 ≤ x) (b : 0 ≤ m)
    (p : 2*d ≥ 70*x+0.996*m-(23.928+12.624+24.585)*x-
        (0.096+0.348+0.016+0.049+0.432)*m) :
    4.4*x+0.027*m ≤ d := by linarith

theorem cone_double {x m d : ℝ} (a : 0 ≤ x) (b : 0 ≤ m)
    (p : 2*d ≥ 70*x+0.996*m-(23.928+12.624+26.220)*x-
        (0.127+0.348+0.016+0.059+0.429)*m) :
    3.6*x+0.008*m ≤ d := by linarith

theorem cone_exposed {x m d : ℝ} (a : 0 ≤ x) (b : 0 ≤ m)
    (p : 2*d ≥ 70*x+0.996*m-(23.928+12.624+30.402+0.002)*x-
        (0.127+0.348+0.016+0.084+0.384+0.004)*m) :
    1.5*x+0.016*m ≤ d := by linarith

theorem cone_flat {d m x : ℝ} (a : 0 ≤ x) (b : 2 ≤ m)
    (p : 0.008*m+x ≤ d) : 0.00001 < d := by linarith

/- Part LII. Scalar identities for the two endpoint cones. -/
theorem wedge_weights (x y : ℝ) :
    let n := x^2 + 3*y^2/4
    ((2*x)^2-n)/3 + ((x+3*y/2)^2-n)/3 + ((-x+3*y/2)^2-n)/3 = n := by
  dsimp
  ring

theorem wedge_ellipse :
    (0.9657:ℝ)^2 < 1-5/3*0.0404 ∧ 1+5/3*0.0404 < (1.0332:ℝ)^2 ∧
    2*(5/3*0.0404:ℝ) < (1-5/3*0.0404)*0.380^2 := by
  norm_num

theorem wedge_cosine (x y c : ℝ) :
    x^2+y^2-2*c*x*y = (x-y)^2 + 2*(1-c)*x*y := by ring

theorem wedge_minimum {x y a b c : ℝ} (h : a ≤ x) (k : b ≤ y)
    (p : 0 ≤ a-c*b) (q : 0 ≤ b-c*a) (s : c ≤ 1) :
    a^2+b^2-2*c*a*b ≤ x^2+y^2-2*c*x*y := by
  have h₁ := mul_nonneg (sub_nonneg.mpr h) p
  have h₂ := mul_nonneg (sub_nonneg.mpr k) q
  have h₃ := mul_nonneg (sub_nonneg.mpr s) (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k))
  linarith [sq_nonneg ((x-a)-(y-b))]

theorem wedge_clamp {a b c : ℝ} (p : 0 ≤ a) (q : b ≤ a)
    (t : c ≤ 1) (u : 0 ≤ b) : 0 ≤ a - c*max b (c*a) := by
  have h := max_le q (mul_le_of_le_one_left p t)
  have h' := u.trans (le_max_left b (c*a))
  exact sub_nonneg.mpr ((mul_le_of_le_one_left h' t).trans h)

theorem wedge_mixed (x y a b : ℝ) :
    (x^2+y^2)*(a^2+b^2)-(x*a+y*b)^2 = (x*b-y*a)^2 := by ring

theorem wedge_geometric (p : ℝ) :
    p*(1+p)/(1-p)^2 - (p/(1-p))^2 = p/(1-p)^2 := by
  rw [div_pow, ← sub_div]
  ring

theorem wedge_bar_one :
    (0.929:ℝ)^2 < 1-5/3*0.0404-0.297443^2*0.34/(1-0.34)^2 := by norm_num

theorem wedge_bar_two :
    (0.951:ℝ)^2 < 1-5/3*0.0404-0.289257^2*0.21/(1-0.21)^2 := by norm_num

theorem wedge_signed {a b : ℝ} (p : a+b = 360)
    (q : a ≤ 228.60) (r : b ≤ 200) :
    -48.60 ≤ a-180 ∧ a-180 ≤ 48.60 := by constructor <;> linarith

theorem wedge_turn {x y d : ℝ} (p : 0 ≤ d) (q : 0.9657 ≤ x) (r : 0.9657 ≤ y) :
    4*0.9657^2*d ≤ (x-y)^2+4*x*y*d := by
  have h : 0.9657^2 ≤ x*y := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h p, sq_nonneg (x-y)]

theorem wedge_sector {x : ℝ} (h : 0.82^2 ≤ x) :
    (1+0.380)*0.947 < 2*x := by linarith

theorem wedge_small {x r : ℝ} (p : x ≤ 0.82^4) (q : r ≤ 1) :
    0.34*r < 0.812-1.02*x := by linarith

theorem wedge_chord (x : ℝ) :
    1-x+x^2 = 3/4+(x-1/2)^2 := by ring

theorem wedge_interval {x a b : ℝ} (p : a ≤ x) (q : x ≤ b) :
    1-x+x^2 ≤ max (1-a+a^2) (1-b+b^2) := by
  by_cases h : 1 ≤ b+x
  · apply le_max_of_le_right
    nlinarith [mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr h)]
  · apply le_max_of_le_left
    have h₁ : a+x ≤ 1 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr h₁)]

theorem wedge_nocollapse {s d : ℝ} (p : 0.54^2*0.75 ≤ s)
    (q : s ≤ 0.40^2+1.0332^2*d) : 0.20^2 < d := by linarith

theorem wedge_projection (x y c : ℝ) :
    x^2+y^2-2*x*y*c = x^2*(1-c^2)+(y-x*c)^2 := by ring

theorem wedge_radial {x y z t : ℝ} (p : 0.812 ≤ x)
    (q : 0.812*z ≤ y) (r : 0 ≤ z) (s : 0 ≤ t) :
    4*0.812^2*z*t ≤ 4*x*y*t := by
  have h : 0.812^2*z ≤ x*y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr p) (show 0 ≤ y by linarith)]
  linarith [mul_le_mul_of_nonneg_right h s]

theorem wedge_angles (n a : ℝ) :
    3*n+a-(n-1) = 2*n+a+1 := by ring

theorem wedge_frame {u v x y z : ℝ} (p : u-v ≤ 0.048*(y-x+1)) :
    u-0.048*(z-x+1/2) ≤ v+0.048*(y-z+1/2) := by linarith

theorem wedge_sum :
    (3292936965+206838742+299715582:ℝ)/10^10+0.020887 < 0.401 := by norm_num

theorem wedge_balance {B M E : ℝ} (p : 0 ≤ B) (q : 0 ≤ M)
    (r : (70-23.928-12.624-22.518)*B +
      (0.996-0.127-0.348-0.016-0.037-0.401)*M ≤ 2*E) :
    5.4*B+0.033*M ≤ E := by linarith

theorem wedge_rise {q G : ℝ} (p : 0.066*q ≤ G) (h : G ≤ 0.00001) :
    q < 1 := by linarith

theorem wedge_cost {P h E H : ℝ} (p : P+1 ≤ h)
    (q : P*H+0.033*(2*(h-P)) ≤ E) : P*H+0.066 ≤ E := by linarith

end SurfaceBounds

#print axioms SurfaceBounds.two_gap_test
#print axioms SurfaceBounds.diminishing_gain
#print axioms SurfaceBounds.retained_columns
#print axioms SurfaceBounds.translation_faults
#print axioms SurfaceBounds.outer_coverage
#print axioms SurfaceBounds.high_interval
#print axioms SurfaceBounds.reflected_gap
#print axioms SurfaceBounds.odd_chord
#print axioms SurfaceBounds.pair_gaps_sum
#print axioms SurfaceBounds.cap_clamp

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
#print axioms SurfaceBounds.inradius
#print axioms SurfaceBounds.half_plane
#print axioms SurfaceBounds.surface_sq
#print axioms SurfaceBounds.trace_positive
#print axioms SurfaceBounds.path_coefficients
#print axioms SurfaceBounds.supercell_gap
#print axioms SurfaceBounds.row_error

#print axioms SurfaceBounds.odd_weights
#print axioms SurfaceBounds.boundary_price
#print axioms SurfaceBounds.alternating_loss
#print axioms SurfaceBounds.vertical_remainder
#print axioms SurfaceBounds.clipped_high
#print axioms SurfaceBounds.calibrated_period
#print axioms SurfaceBounds.clipped_low
#print axioms SurfaceBounds.occupancy_lines
#print axioms SurfaceBounds.occupancy_sizes

#print axioms SurfaceBounds.double_anchor
#print axioms SurfaceBounds.two_tolerances

#print axioms SurfaceBounds.guarded_third
#print axioms SurfaceBounds.lift_kink
#print axioms SurfaceBounds.lift_shifts
#print axioms SurfaceBounds.lift_margin
#print axioms SurfaceBounds.expanded_supports
#print axioms SurfaceBounds.lifted_low
#print axioms SurfaceBounds.lifted_high
#print axioms SurfaceBounds.common_high
#print axioms SurfaceBounds.lift_clip
#print axioms SurfaceBounds.lift_cells
#print axioms SurfaceBounds.mobile_patch
#print axioms SurfaceBounds.open_cap_cost

#print axioms SurfaceBounds.metric_weights
#print axioms SurfaceBounds.metric_triangle_norm
#print axioms SurfaceBounds.metric_variance
#print axioms SurfaceBounds.metric_jump
#print axioms SurfaceBounds.metric_stress
#print axioms SurfaceBounds.metric_trace
#print axioms SurfaceBounds.metric_omission
#print axioms SurfaceBounds.metric_bound
#print axioms SurfaceBounds.metric_shortening
#print axioms SurfaceBounds.metric_sector
#print axioms SurfaceBounds.metric_count
#print axioms SurfaceBounds.metric_failure
#print axioms SurfaceBounds.detached_budget
#print axioms SurfaceBounds.detached_cut

#print axioms SurfaceBounds.film_delete
#print axioms SurfaceBounds.film_wall
#print axioms SurfaceBounds.film_trace
#print axioms SurfaceBounds.film_cut
#print axioms SurfaceBounds.film_endpoint
#print axioms SurfaceBounds.film_orientation
#print axioms SurfaceBounds.film_parity
#print axioms SurfaceBounds.film_area
#print axioms SurfaceBounds.film_work
#print axioms SurfaceBounds.film_derivative
#print axioms SurfaceBounds.film_integral
#print axioms SurfaceBounds.film_saturation
#print axioms SurfaceBounds.film_penalty
#print axioms SurfaceBounds.film_penalty_strict
#print axioms SurfaceBounds.end_force
#print axioms SurfaceBounds.end_cases
#print axioms SurfaceBounds.end_move
#print axioms SurfaceBounds.end_count
#print axioms SurfaceBounds.end_cut
#print axioms SurfaceBounds.tube_steps
#print axioms SurfaceBounds.tube_transport
#print axioms SurfaceBounds.tube_labels
#print axioms SurfaceBounds.tube_clamp
#print axioms SurfaceBounds.tube_width
#print axioms SurfaceBounds.tube_disk
#print axioms SurfaceBounds.tube_area
#print axioms SurfaceBounds.tube_short
#print axioms SurfaceBounds.tube_facet
#print axioms SurfaceBounds.tube_terminal
#print axioms SurfaceBounds.arc_mono
#print axioms SurfaceBounds.arc_removal
#print axioms SurfaceBounds.arc_failure
#print axioms SurfaceBounds.arc_gap_count

#print axioms SurfaceBounds.cyl_heights
#print axioms SurfaceBounds.cyl_delete
#print axioms SurfaceBounds.cyl_mirror
#print axioms SurfaceBounds.cyl_deficit
#print axioms SurfaceBounds.cyl_angles
#print axioms SurfaceBounds.cyl_flat
#print axioms SurfaceBounds.cyl_chord
#print axioms SurfaceBounds.cyl_weights
#print axioms SurfaceBounds.cyl_first_boot
#print axioms SurfaceBounds.cyl_second_boot
#print axioms SurfaceBounds.cyl_modes
#print axioms SurfaceBounds.cyl_neighbors
#print axioms SurfaceBounds.cyl_row
#print axioms SurfaceBounds.cyl_full
#print axioms SurfaceBounds.cyl_peak
#print axioms SurfaceBounds.cyl_small_root
#print axioms SurfaceBounds.cyl_mean
#print axioms SurfaceBounds.cyl_flatten
#print axioms SurfaceBounds.cyl_window
#print axioms SurfaceBounds.cyl_move
#print axioms SurfaceBounds.cyl_incidence
#print axioms SurfaceBounds.cyl_centres
#print axioms SurfaceBounds.cyl_rectangles
#print axioms SurfaceBounds.cyl_reserve
#print axioms SurfaceBounds.cyl_increment

#print axioms SurfaceBounds.intrinsic_low
#print axioms SurfaceBounds.intrinsic_aliases
#print axioms SurfaceBounds.intrinsic_high
#print axioms SurfaceBounds.intrinsic_bonds
#print axioms SurfaceBounds.intrinsic_push
#print axioms SurfaceBounds.intrinsic_descent
#print axioms SurfaceBounds.intrinsic_secant
#print axioms SurfaceBounds.intrinsic_jumps
#print axioms SurfaceBounds.intrinsic_trace
#print axioms SurfaceBounds.intrinsic_metric
#print axioms SurfaceBounds.intrinsic_euler
#print axioms SurfaceBounds.intrinsic_turns
#print axioms SurfaceBounds.intrinsic_two_inserts
#print axioms SurfaceBounds.intrinsic_blocks
#print axioms SurfaceBounds.intrinsic_disk
#print axioms SurfaceBounds.intrinsic_fan
#print axioms SurfaceBounds.intrinsic_force
#print axioms SurfaceBounds.intrinsic_apex
#print axioms SurfaceBounds.intrinsic_radius
#print axioms SurfaceBounds.intrinsic_walk
#print axioms SurfaceBounds.intrinsic_index
#print axioms SurfaceBounds.intrinsic_cut
#print axioms SurfaceBounds.intrinsic_outgoing
#print axioms SurfaceBounds.intrinsic_vacancy
#print axioms SurfaceBounds.intrinsic_runs
#print axioms SurfaceBounds.intrinsic_exceptions

#print axioms SurfaceBounds.holes_quarter
#print axioms SurfaceBounds.holes_bar
#print axioms SurfaceBounds.holes_vertical
#print axioms SurfaceBounds.holes_project_length
#print axioms SurfaceBounds.holes_primitive
#print axioms SurfaceBounds.holes_projection_norm
#print axioms SurfaceBounds.holes_defect
#print axioms SurfaceBounds.holes_recover
#print axioms SurfaceBounds.holes_triple
#print axioms SurfaceBounds.holes_mesh
#print axioms SurfaceBounds.holes_narrow
#print axioms SurfaceBounds.holes_wide
#print axioms SurfaceBounds.holes_saving
#print axioms SurfaceBounds.holes_segment
#print axioms SurfaceBounds.holes_disks
#print axioms SurfaceBounds.holes_shell
#print axioms SurfaceBounds.holes_cutoff

#print axioms SurfaceBounds.charts_meet
#print axioms SurfaceBounds.charts_cycle
#print axioms SurfaceBounds.charts_pair
#print axioms SurfaceBounds.charts_transport
#print axioms SurfaceBounds.charts_flux
#print axioms SurfaceBounds.charts_unpaid
#print axioms SurfaceBounds.charts_first
#print axioms SurfaceBounds.charts_second
#print axioms SurfaceBounds.charts_shell
#print axioms SurfaceBounds.charts_tilt
#print axioms SurfaceBounds.charts_short_first
#print axioms SurfaceBounds.charts_short_second
#print axioms SurfaceBounds.charts_count
#print axioms SurfaceBounds.charts_ramp
#print axioms SurfaceBounds.charts_hole
#print axioms SurfaceBounds.step_fan
#print axioms SurfaceBounds.step_angle
#print axioms SurfaceBounds.step_angle_long
#print axioms SurfaceBounds.step_disk
#print axioms SurfaceBounds.step_insert
#print axioms SurfaceBounds.step_path
#print axioms SurfaceBounds.step_identify
#print axioms SurfaceBounds.step_count
#print axioms SurfaceBounds.step_variance
#print axioms SurfaceBounds.step_height
#print axioms SurfaceBounds.step_booking
#print axioms SurfaceBounds.step_sum_short
#print axioms SurfaceBounds.step_sum_long
#print axioms SurfaceBounds.step_force
#print axioms SurfaceBounds.step_force_all
#print axioms SurfaceBounds.step_saving
#print axioms SurfaceBounds.step_exclusion

#print axioms SurfaceBounds.wide_oriented
#print axioms SurfaceBounds.wide_fan
#print axioms SurfaceBounds.wide_corner
#print axioms SurfaceBounds.wide_global
#print axioms SurfaceBounds.wide_stress
#print axioms SurfaceBounds.wide_complete
#print axioms SurfaceBounds.wide_count
#print axioms SurfaceBounds.wide_price
#print axioms SurfaceBounds.wide_remote
#print axioms SurfaceBounds.wide_boundary
#print axioms SurfaceBounds.wide_short

#print axioms SurfaceBounds.row_circle_coeff
#print axioms SurfaceBounds.row_translate
#print axioms SurfaceBounds.row_degree
#print axioms SurfaceBounds.row_gap_angles
#print axioms SurfaceBounds.row_three_turns
#print axioms SurfaceBounds.row_two_steps
#print axioms SurfaceBounds.row_frame
#print axioms SurfaceBounds.row_single
#print axioms SurfaceBounds.row_double
#print axioms SurfaceBounds.row_two_flanks
#print axioms SurfaceBounds.row_winding
#print axioms SurfaceBounds.row_outer
#print axioms SurfaceBounds.row_attachment
#print axioms SurfaceBounds.row_exclusion
#print axioms SurfaceBounds.level_half
#print axioms SurfaceBounds.level_triangles
#print axioms SurfaceBounds.level_altitude
#print axioms SurfaceBounds.level_root
#print axioms SurfaceBounds.level_turn
#print axioms SurfaceBounds.level_pressure
#print axioms SurfaceBounds.level_projection
#print axioms SurfaceBounds.level_radial
#print axioms SurfaceBounds.level_lift
#print axioms SurfaceBounds.level_cost
#print axioms SurfaceBounds.level_residual

#print axioms SurfaceBounds.seam_euler
#print axioms SurfaceBounds.seam_comparison
#print axioms SurfaceBounds.seam_exterior
#print axioms SurfaceBounds.seam_variance
#print axioms SurfaceBounds.seam_phase
#print axioms SurfaceBounds.seam_cost
#print axioms SurfaceBounds.seam_midpoint
#print axioms SurfaceBounds.seam_tip_credit
#print axioms SurfaceBounds.seam_pair_charge
#print axioms SurfaceBounds.seam_tip_cases
#print axioms SurfaceBounds.seam_transfer
#print axioms SurfaceBounds.seam_two_paths
#print axioms SurfaceBounds.seam_absorb
#print axioms SurfaceBounds.seam_small_cost
#print axioms SurfaceBounds.seam_root

#print axioms SurfaceBounds.crest_cover
#print axioms SurfaceBounds.crest_kernel
#print axioms SurfaceBounds.crest_budget
#print axioms SurfaceBounds.crest_force
#print axioms SurfaceBounds.crest_forward
#print axioms SurfaceBounds.crest_two_stars
#print axioms SurfaceBounds.crest_split
#print axioms SurfaceBounds.crest_projection
#print axioms SurfaceBounds.crest_last_gap
#print axioms SurfaceBounds.crest_orbit
#print axioms SurfaceBounds.crest_pair
#print axioms SurfaceBounds.crest_triple
#print axioms SurfaceBounds.crest_tall
#print axioms SurfaceBounds.crest_span

#print axioms SurfaceBounds.joint_tilt
#print axioms SurfaceBounds.joint_delete
#print axioms SurfaceBounds.joint_two
#print axioms SurfaceBounds.joint_first
#print axioms SurfaceBounds.joint_loss
#print axioms SurfaceBounds.joint_stretch
#print axioms SurfaceBounds.joint_collective
#print axioms SurfaceBounds.joint_charge
#print axioms SurfaceBounds.joint_triple
#print axioms SurfaceBounds.joint_local_force
#print axioms SurfaceBounds.joint_summit
#print axioms SurfaceBounds.rim_phase
#print axioms SurfaceBounds.rim_first_placement
#print axioms SurfaceBounds.rim_shared
#print axioms SurfaceBounds.rim_one_square
#print axioms SurfaceBounds.rim_triangles
#print axioms SurfaceBounds.rim_five_faces
#print axioms SurfaceBounds.rim_stress
#print axioms SurfaceBounds.rim_strain
#print axioms SurfaceBounds.rim_inverse

#print axioms SurfaceBounds.five_diagonal
#print axioms SurfaceBounds.five_next
#print axioms SurfaceBounds.five_lift
#print axioms SurfaceBounds.five_error
#print axioms SurfaceBounds.five_shell
#print axioms SurfaceBounds.five_far
#print axioms SurfaceBounds.five_one
#print axioms SurfaceBounds.five_two
#print axioms SurfaceBounds.five_three
#print axioms SurfaceBounds.five_exterior

#print axioms SurfaceBounds.six_corner
#print axioms SurfaceBounds.six_rim
#print axioms SurfaceBounds.six_face
#print axioms SurfaceBounds.six_disk
#print axioms SurfaceBounds.six_depth
#print axioms SurfaceBounds.six_projection
#print axioms SurfaceBounds.six_second
#print axioms SurfaceBounds.six_tail
#print axioms SurfaceBounds.six_leaf
#print axioms SurfaceBounds.six_pentagon
#print axioms SurfaceBounds.six_split
#print axioms SurfaceBounds.six_single
#print axioms SurfaceBounds.six_double
#print axioms SurfaceBounds.six_gap
#print axioms SurfaceBounds.six_exterior
#print axioms SurfaceBounds.six_higher
#print axioms SurfaceBounds.opposed_quadratic
#print axioms SurfaceBounds.opposed_short
#print axioms SurfaceBounds.opposed_tilt
#print axioms SurfaceBounds.opposed_contact
#print axioms SurfaceBounds.opposed_count
#print axioms SurfaceBounds.opposed_nine
#print axioms SurfaceBounds.opposed_exterior
#print axioms SurfaceBounds.opposed_reflection
#print axioms SurfaceBounds.opposed_pair
#print axioms SurfaceBounds.opposed_depth
#print axioms SurfaceBounds.opposed_reserve
#print axioms SurfaceBounds.opposed_eight
#print axioms SurfaceBounds.opposed_weight
#print axioms SurfaceBounds.opposed_obstruction
#print axioms SurfaceBounds.opposed_third
#print axioms SurfaceBounds.opposed_clearance

#print axioms SurfaceBounds.last_block
#print axioms SurfaceBounds.last_weight
#print axioms SurfaceBounds.last_compare
#print axioms SurfaceBounds.last_deletion
#print axioms SurfaceBounds.last_deeper
#print axioms SurfaceBounds.last_new_site
#print axioms SurfaceBounds.last_initial
#print axioms SurfaceBounds.last_nearest
#print axioms SurfaceBounds.last_bill
#print axioms SurfaceBounds.last_seven
#print axioms SurfaceBounds.seven_chord
#print axioms SurfaceBounds.seven_square
#print axioms SurfaceBounds.seven_polygon
#print axioms SurfaceBounds.seven_disk
#print axioms SurfaceBounds.seven_rim
#print axioms SurfaceBounds.seven_direction
#print axioms SurfaceBounds.seven_extra
#print axioms SurfaceBounds.seven_first
#print axioms SurfaceBounds.seven_second
#print axioms SurfaceBounds.seven_table
#print axioms SurfaceBounds.seven_higher
#print axioms SurfaceBounds.seven_next
#print axioms SurfaceBounds.seven_preserve
#print axioms SurfaceBounds.seven_descent
#print axioms SurfaceBounds.seven_profile
#print axioms SurfaceBounds.seven_exterior
#print axioms SurfaceBounds.band_five
#print axioms SurfaceBounds.band_seven
#print axioms SurfaceBounds.band_six
#print axioms SurfaceBounds.band_cosine
#print axioms SurfaceBounds.band_triangle
#print axioms SurfaceBounds.band_bootstrap
#print axioms SurfaceBounds.band_angles
#print axioms SurfaceBounds.band_sum
#print axioms SurfaceBounds.band_compression
#print axioms SurfaceBounds.band_turn
#print axioms SurfaceBounds.band_rim_turn
#print axioms SurfaceBounds.band_radial
#print axioms SurfaceBounds.band_shells
#print axioms SurfaceBounds.band_energy
#print axioms SurfaceBounds.band_cost
#print axioms SurfaceBounds.band_dichotomy
#print axioms SurfaceBounds.band_patches
#print axioms SurfaceBounds.band_disjoint
#print axioms SurfaceBounds.band_exterior
#print axioms SurfaceBounds.coupled_lift
#print axioms SurfaceBounds.coupled_row
#print axioms SurfaceBounds.coupled_diagonal
#print axioms SurfaceBounds.coupled_metric
#print axioms SurfaceBounds.coupled_projection
#print axioms SurfaceBounds.coupled_direction
#print axioms SurfaceBounds.coupled_rotation
#print axioms SurfaceBounds.coupled_excess
#print axioms SurfaceBounds.coupled_count
#print axioms SurfaceBounds.coupled_exterior
#print axioms SurfaceBounds.strip_choice
#print axioms SurfaceBounds.strip_period
#print axioms SurfaceBounds.strip_norm
#print axioms SurfaceBounds.strip_contract
#print axioms SurfaceBounds.strip_average
#print axioms SurfaceBounds.strip_difference
#print axioms SurfaceBounds.strip_cost
#print axioms SurfaceBounds.strip_no_hole
#print axioms SurfaceBounds.strip_step
#print axioms SurfaceBounds.strip_near
#print axioms SurfaceBounds.strip_induction
#print axioms SurfaceBounds.shallow_contact
#print axioms SurfaceBounds.shallow_length
#print axioms SurfaceBounds.shallow_charge
#print axioms SurfaceBounds.shallow_primitive
#print axioms SurfaceBounds.shallow_pack
#print axioms SurfaceBounds.shallow_lower
#print axioms SurfaceBounds.probe_lengths
#print axioms SurfaceBounds.probe_charge
#print axioms SurfaceBounds.probe_ripple
#print axioms SurfaceBounds.probe_centre
#print axioms SurfaceBounds.probe_contraction
#print axioms SurfaceBounds.probe_short
#print axioms SurfaceBounds.probe_insert
#print axioms SurfaceBounds.probe_delete
#print axioms SurfaceBounds.probe_gap
#print axioms SurfaceBounds.probe_vertical
#print axioms SurfaceBounds.probe_derivative
#print axioms SurfaceBounds.probe_seam_price
#print axioms SurfaceBounds.probe_displacement
#print axioms SurfaceBounds.probe_cut_cost
#print axioms SurfaceBounds.probe_budget
#print axioms SurfaceBounds.probe_two_slabs
#print axioms SurfaceBounds.probe_mean
#print axioms SurfaceBounds.probe_recurrence
#print axioms SurfaceBounds.probe_scale
#print axioms SurfaceBounds.probe_coefficient
#print axioms SurfaceBounds.probe_alternative
#print axioms SurfaceBounds.probe_faces
#print axioms SurfaceBounds.probe_area_cost
#print axioms SurfaceBounds.probe_count_gap
#print axioms SurfaceBounds.rim_absorb
#print axioms SurfaceBounds.rim_rotations
#print axioms SurfaceBounds.rim_metric
#print axioms SurfaceBounds.rim_altitude
#print axioms SurfaceBounds.rim_turn_case
#print axioms SurfaceBounds.rim_horizontal_pair
#print axioms SurfaceBounds.rim_expansion_credit
#print axioms SurfaceBounds.rim_first_shift
#print axioms SurfaceBounds.rim_patch
#print axioms SurfaceBounds.rim_five
#print axioms SurfaceBounds.rim_two_five
#print axioms SurfaceBounds.rim_two_lifts
#print axioms SurfaceBounds.rim_arms
#print axioms SurfaceBounds.rim_pair_count
#print axioms SurfaceBounds.rim_disk
#print axioms SurfaceBounds.rim_tip
#print axioms SurfaceBounds.rim_exterior
#print axioms SurfaceBounds.period_rank
#print axioms SurfaceBounds.period_tail_rank
#print axioms SurfaceBounds.period_trace
#print axioms SurfaceBounds.period_covariance
#print axioms SurfaceBounds.period_weights
#print axioms SurfaceBounds.period_shear
#print axioms SurfaceBounds.period_pair
#print axioms SurfaceBounds.period_unit
#print axioms SurfaceBounds.period_finite
#print axioms SurfaceBounds.period_flanks
#print axioms SurfaceBounds.period_patch
#print axioms SurfaceBounds.period_caps
#print axioms SurfaceBounds.period_terrace
#print axioms SurfaceBounds.period_six
#print axioms SurfaceBounds.period_arm
#print axioms SurfaceBounds.period_centroid
#print axioms SurfaceBounds.period_winding
#print axioms SurfaceBounds.period_obstruction
#print axioms SurfaceBounds.period_omitted
#print axioms SurfaceBounds.roof_reflect
#print axioms SurfaceBounds.roof_compact
#print axioms SurfaceBounds.roof_spacing
#print axioms SurfaceBounds.roof_cone
#print axioms SurfaceBounds.roof_project
#print axioms SurfaceBounds.roof_narrow
#print axioms SurfaceBounds.roof_wide
#print axioms SurfaceBounds.roof_path
#print axioms SurfaceBounds.roof_gap
#print axioms SurfaceBounds.roof_stress
#print axioms SurfaceBounds.roof_two
#print axioms SurfaceBounds.roof_three
#print axioms SurfaceBounds.roof_first
#print axioms SurfaceBounds.roof_second
#print axioms SurfaceBounds.roof_disk
#print axioms SurfaceBounds.roof_noeast
#print axioms SurfaceBounds.roof_turns
#print axioms SurfaceBounds.roof_cut
#print axioms SurfaceBounds.corner_average
#print axioms SurfaceBounds.corner_cancel
#print axioms SurfaceBounds.corner_shift
#print axioms SurfaceBounds.corner_two
#print axioms SurfaceBounds.corner_harmonic
#print axioms SurfaceBounds.corner_primitives
#print axioms SurfaceBounds.corner_cauchy
#print axioms SurfaceBounds.corner_halfplane
#print axioms SurfaceBounds.corner_chord
#print axioms SurfaceBounds.corner_cone
#print axioms SurfaceBounds.corner_slope
#print axioms SurfaceBounds.corner_depth
#print axioms SurfaceBounds.corner_telescope
#print axioms SurfaceBounds.corner_first
#print axioms SurfaceBounds.corner_second
#print axioms SurfaceBounds.corner_full
#print axioms SurfaceBounds.corner_insertion
#print axioms SurfaceBounds.corner_perimeter
#print axioms SurfaceBounds.corner_winding
#print axioms SurfaceBounds.corner_exclude
#print axioms SurfaceBounds.relocate_identity
#print axioms SurfaceBounds.relocate_shift
#print axioms SurfaceBounds.relocate_images
#print axioms SurfaceBounds.relocate_disk
#print axioms SurfaceBounds.relocate_force
#print axioms SurfaceBounds.relocate_force_fine
#print axioms SurfaceBounds.relocate_tangent
#print axioms SurfaceBounds.relocate_half
#print axioms SurfaceBounds.relocate_gap
#print axioms SurfaceBounds.relocate_chord
#print axioms SurfaceBounds.relocate_decrease
#print axioms SurfaceBounds.relocate_pair
#print axioms SurfaceBounds.relocate_period
#print axioms SurfaceBounds.relocate_finite
#print axioms SurfaceBounds.relocate_count
#print axioms SurfaceBounds.relocate_cut
#print axioms SurfaceBounds.coord_spoke
#print axioms SurfaceBounds.coord_outer
#print axioms SurfaceBounds.coord_rim
#print axioms SurfaceBounds.coord_shifts
#print axioms SurfaceBounds.coord_correction
#print axioms SurfaceBounds.coord_distant
#print axioms SurfaceBounds.coord_force
#print axioms SurfaceBounds.coord_periodic
#print axioms SurfaceBounds.coord_finite
#print axioms SurfaceBounds.coord_wedge
#print axioms SurfaceBounds.coord_angles
#print axioms SurfaceBounds.coord_fan_seven
#print axioms SurfaceBounds.coord_fan_large
#print axioms SurfaceBounds.coord_fan_short
#print axioms SurfaceBounds.coord_budget
#print axioms SurfaceBounds.coord_cut
#print axioms SurfaceBounds.coord_discount
#print axioms SurfaceBounds.coord_discount_two
#print axioms SurfaceBounds.coord_tip
#print axioms SurfaceBounds.coord_projection
#print axioms SurfaceBounds.tip_delete
#print axioms SurfaceBounds.tip_pair_delete
#print axioms SurfaceBounds.tip_winding
#print axioms SurfaceBounds.tip_balance
#print axioms SurfaceBounds.tip_row
#print axioms SurfaceBounds.tip_triangle_height
#print axioms SurfaceBounds.tip_force
#print axioms SurfaceBounds.tip_project
#print axioms SurfaceBounds.tip_three_points
#print axioms SurfaceBounds.tip_extension
#print axioms SurfaceBounds.tip_angular
#print axioms SurfaceBounds.tip_adjust
#print axioms SurfaceBounds.tip_negative
#print axioms SurfaceBounds.tip_norm
#print axioms SurfaceBounds.tip_images
#print axioms SurfaceBounds.tip_four_cases
#print axioms SurfaceBounds.tip_pair_cost
#print axioms SurfaceBounds.tip_ear_cost
#print axioms SurfaceBounds.tip_bridge
#print axioms SurfaceBounds.tip_pore
#print axioms SurfaceBounds.notch_attachment
#print axioms SurfaceBounds.notch_credit
#print axioms SurfaceBounds.notch_charge
#print axioms SurfaceBounds.notch_angular
#print axioms SurfaceBounds.notch_sides
#print axioms SurfaceBounds.notch_rotation
#print axioms SurfaceBounds.notch_cancel
#print axioms SurfaceBounds.notch_star
#print axioms SurfaceBounds.notch_chord
#print axioms SurfaceBounds.notch_force
#print axioms SurfaceBounds.notch_range
#print axioms SurfaceBounds.notch_opposed
#print axioms SurfaceBounds.notch_one
#print axioms SurfaceBounds.notch_pair
#print axioms SurfaceBounds.notch_both
#print axioms SurfaceBounds.notch_low
#print axioms SurfaceBounds.notch_high
#print axioms SurfaceBounds.notch_arc
#print axioms SurfaceBounds.notch_triangle
#print axioms SurfaceBounds.notch_pendant
#print axioms SurfaceBounds.notch_two_leaves
#print axioms SurfaceBounds.notch_length
#print axioms SurfaceBounds.cone_spacing
#print axioms SurfaceBounds.cone_supp
#print axioms SurfaceBounds.cone_height
#print axioms SurfaceBounds.cone_mixed
#print axioms SurfaceBounds.cone_loss
#print axioms SurfaceBounds.cone_span
#print axioms SurfaceBounds.cone_skip
#print axioms SurfaceBounds.cone_record
#print axioms SurfaceBounds.cone_forced
#print axioms SurfaceBounds.cone_cap
#print axioms SurfaceBounds.cone_telescoping
#print axioms SurfaceBounds.cone_neighbour
#print axioms SurfaceBounds.cone_inward
#print axioms SurfaceBounds.cone_drop
#print axioms SurfaceBounds.cone_tilt
#print axioms SurfaceBounds.cone_refund
#print axioms SurfaceBounds.cone_charge
#print axioms SurfaceBounds.cone_transfer
#print axioms SurfaceBounds.cone_free
#print axioms SurfaceBounds.cone_double
#print axioms SurfaceBounds.cone_exposed
#print axioms SurfaceBounds.cone_flat
#print axioms SurfaceBounds.wedge_weights
#print axioms SurfaceBounds.wedge_ellipse
#print axioms SurfaceBounds.wedge_cosine
#print axioms SurfaceBounds.wedge_minimum
#print axioms SurfaceBounds.wedge_clamp
#print axioms SurfaceBounds.wedge_mixed
#print axioms SurfaceBounds.wedge_geometric
#print axioms SurfaceBounds.wedge_bar_one
#print axioms SurfaceBounds.wedge_bar_two
#print axioms SurfaceBounds.wedge_signed
#print axioms SurfaceBounds.wedge_turn
#print axioms SurfaceBounds.wedge_sector
#print axioms SurfaceBounds.wedge_small
#print axioms SurfaceBounds.wedge_chord
#print axioms SurfaceBounds.wedge_interval
#print axioms SurfaceBounds.wedge_nocollapse
#print axioms SurfaceBounds.wedge_projection
#print axioms SurfaceBounds.wedge_radial
#print axioms SurfaceBounds.wedge_angles
#print axioms SurfaceBounds.wedge_frame
#print axioms SurfaceBounds.wedge_sum
#print axioms SurfaceBounds.wedge_balance
#print axioms SurfaceBounds.wedge_rise
#print axioms SurfaceBounds.wedge_cost
