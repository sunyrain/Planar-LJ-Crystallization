import SpecFourier
import SpecOrigin
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

abbrev Index := ℤ × ℤ

def form (p : Index) : ℝ := (p.1:ℝ)^2 + p.1*p.2 + (p.2:ℝ)^2

theorem form_lower (p : Index) : ((p.1:ℝ)^2 + (p.2:ℝ)^2)/2 ≤ form p := by
  unfold form
  linarith [sq_nonneg ((p.1:ℝ)+p.2)]

theorem form_nonneg (p : Index) : 0 ≤ form p :=
  le_trans (by positivity) (form_lower p)

def atom (z : ℂ) (s : ℝ) := Complex.exp (-↑Real.pi*z*s)
def theta (z : ℂ) := ∑' p : Index, atom z (form p)

theorem atom_norm (z : ℂ) (s : ℝ) :
    ‖atom z s‖ = Real.exp (-Real.pi*z.re*s) := by
  simp [atom,Complex.norm_exp]

theorem line_sum {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c*(n:ℝ)^2)) := by
  have h : Summable (fun n : ℕ => Real.exp (-c*(n:ℝ)^2)) := by
    apply Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hc)
    intro n
    exact_mod_cast (by nlinarith [Nat.zero_le n] : n ≤ n^2)
  simpa [summable_int_iff_summable_nat_and_neg] using And.intro h h

theorem plane_sum {z : ℂ} (hz : 0 < z.re) : Summable (fun p => atom z (form p)) := by
  have ha := line_sum (show 0 < Real.pi*z.re/2 by positivity)
  apply (ha.mul_of_nonneg ha (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)).of_norm_bounded
  intro p
  rw [atom_norm,← Real.exp_add]
  apply Real.exp_monotone
  linarith only [mul_le_mul_of_nonneg_left (form_lower p) (mul_pos Real.pi_pos hz).le]

theorem nz {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by rintro rfl; simp at hz

theorem pos_inv {z : ℂ} (hz : 0 < z.re) : 0 < z⁻¹.re := by
  rw [Complex.inv_re]
  exact div_pos hz (Complex.normSq_pos.mpr (nz hz))

def partner (b : ℝ) (z : ℂ) := 1 / ((b:ℂ)^2*z)

theorem pos_partner {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    0 < (partner b z).re := by
  rw [partner,one_div]
  apply pos_inv
  rw [← Complex.ofReal_pow,Complex.re_ofReal_mul]
  positivity

theorem scaled_roots {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    z^(1/2:ℂ) * ((b:ℂ)^2*z)^(1/2:ℂ) = b*z := by
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [Complex.cpow_def_of_ne_zero (nz hz),Complex.cpow_def_of_ne_zero
    (mul_ne_zero (pow_ne_zero _ hb') (nz hz)),← Complex.exp_add,← Complex.ofReal_pow,
    Complex.log_ofReal_mul (sq_pos_of_pos hb) (nz hz),Real.log_pow]
  push_cast
  rw [show Complex.log z*(1/2:ℂ)+(2*↑(Real.log b)+Complex.log z)*(1/2:ℂ) =
    ↑(Real.log b)+Complex.log z by ring,Complex.exp_add,Complex.exp_log (nz hz),
    ← Complex.ofReal_exp,Real.exp_log hb]

end PlanarLJ.Spectral
