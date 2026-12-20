import GaussSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

private def mixed (b : ℝ) (z : ℂ) (i m : ℤ) : ℂ :=
  Complex.exp (-↑Real.pi*((b:ℂ)^2*z)*(i:ℂ)^2 + ↑Real.pi*Complex.I*m*i
    - ↑Real.pi/z*(m:ℂ)^2)

private theorem mixed_sum {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    Summable (Function.uncurry (mixed b z)) := by
  have hi := pos_inv hz
  have hf := line_sum (show 0 < Real.pi*b^2*z.re by positivity)
  have hg := line_sum (show 0 < Real.pi*z⁻¹.re by positivity)
  apply (hf.mul_of_nonneg hg (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)).of_norm_bounded
  rintro ⟨i,m⟩
  rw [Function.uncurry_apply_pair,mixed,Complex.norm_exp,← Real.exp_add]
  apply le_of_eq
  congr 1
  rw [div_eq_mul_inv,← Complex.ofReal_intCast i,← Complex.ofReal_intCast m,
    ← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_pow]
  simp [pow_two,Complex.mul_re]
  ring

private theorem square_b {B : Bulk ℝ} (hb : B.correct) :
    (B.b:ℂ)^2 = 3/4 := by
  rw [← Complex.ofReal_pow,show B.b^2 = 3/4 by nlinarith [hb.2.1]]
  norm_num

private theorem first_sum {B : Bulk ℝ} (hb : B.correct) {z : ℂ}
    (hz : 0 < z.re) (i : ℤ) :
    (∑' j : ℤ, atom z (form (i,j))) =
    1/z^(1/2:ℂ) * ∑' m, mixed B.b z i m := by
  have hn := nz hz
  have he := congrArg (fun x => Complex.exp (-↑Real.pi*z*(i:ℂ)^2)*x)
    (Complex.tsum_exp_neg_quadratic hz (-z*i/2))
  dsimp only at he
  rw [mul_left_comm (Complex.exp _) (1/_),← tsum_mul_left,← tsum_mul_left] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply tsum_congr
    intro j
    rw [← Complex.exp_add,atom,form]
    push_cast
    congr 1
    ring
  congr 1
  apply tsum_congr
  intro m
  rw [← Complex.exp_add,mixed,square_b hb]
  congr 1
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem second_sum {B : Bulk ℝ} (hb : B.correct) {z : ℂ}
    (hz : 0 < z.re) (m : ℤ) :
    (∑' i, mixed B.b z i m) = 1/((B.b:ℂ)^2*z)^(1/2:ℂ) *
      ∑' j : ℤ, atom (partner B.b z) (form (m,j)) := by
  have hn := nz hz
  have h : 0 < ((B.b:ℂ)^2*z).re := by
    rw [← Complex.ofReal_pow,Complex.re_ofReal_mul]
    have := hb.1
    positivity
  have he := congrArg (fun x => Complex.exp (-↑Real.pi/z*(m:ℂ)^2)*x)
    (Complex.tsum_exp_neg_quadratic h (Complex.I*m/2))
  dsimp only at he
  rw [mul_left_comm (Complex.exp _) (1/_),← tsum_mul_left,← tsum_mul_left] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply tsum_congr
    intro i
    rw [← Complex.exp_add,mixed]
    congr 1
    ring
  congr 1
  rw [← (Equiv.neg ℤ).tsum_eq (fun j => atom _ (form (m,j)))]
  apply tsum_congr
  intro j
  rw [← Complex.exp_add,atom,form,partner,square_b hb]
  simp only [Equiv.neg_apply]
  push_cast
  rw [← mul_div_assoc Complex.I,← mul_assoc Complex.I Complex.I,← sq,Complex.I_sq]
  congr 1
  field_simp
  ring

/-- Triangular lattice Poisson identity throughout the complex right half-plane. -/
theorem theta_dual {B : Bulk ℝ} (hb : B.correct) {z : ℂ} (hz : 0 < z.re) :
    theta z = 1/(B.b*z) * theta (partner B.b z) := by
  rw [theta,theta,(plane_sum hz).tsum_prod,(plane_sum (pos_partner hb.1 hz)).tsum_prod]
  simp_rw [first_sum hb hz]
  rw [tsum_mul_left,← (mixed_sum hb.1 hz).tsum_comm]
  simp_rw [second_sum hb hz]
  rw [tsum_mul_left,← mul_assoc,div_mul_div_comm,one_mul,scaled_roots hb.1 hz]

end PlanarLJ.Spectral
