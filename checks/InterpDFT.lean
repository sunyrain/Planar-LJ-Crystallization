import GaussExplicit
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

open Coefficients

/-- The half-step grid in the companion calculation. -/
def point31 (k : ℕ) : ℝ := 18*(2*k+1)/31
def read31 (f : ℝ → ℂ) (j : ℤ) :=
  (∑ k ∈ Finset.range 31, f (point31 k) * phase (-gridFreq j) (point31 k))/31

def turn31 (m : ℤ) := (m:ℂ)/31 * (2 * ↑Real.pi * Complex.I)

theorem rotor31 (m : ℤ) (hm : m ≠ 0) (hs : |m| < 31) :
    ∑ k ∈ Finset.range 31, (Complex.exp (turn31 m))^k = 0 := by
  have hn : Complex.exp (turn31 m) ≠ 1 := by
    intro he
    obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp he
    have ht : 2 * (Real.pi:ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hf : (m:ℂ)/31 = z := mul_right_cancel₀ ht hz
    rw [div_eq_iff (by norm_num : (31:ℂ) ≠ 0)] at hf
    have hi : m = z*31 := by exact_mod_cast hf
    rw [abs_lt] at hs
    omega
  have hp : (Complex.exp (turn31 m))^31 = 1 := by
    rw [← Complex.exp_nat_mul,turn31,show (↑(31:ℕ):ℂ) * ((m:ℂ)/31*(2*↑Real.pi*Complex.I)) =
      ↑m*(2*↑Real.pi*Complex.I) by push_cast; ring,Complex.exp_int_mul_two_pi_mul_I]
  rw [geom_sum_eq hn,hp,sub_self,zero_div]

theorem ortho31 {i j : ℤ} (hi : i ∈ modes) (hj : j ∈ modes) :
    ∑ k ∈ Finset.range 31, phase (gridFreq i) (point31 k) *
      phase (-gridFreq j) (point31 k) = if i = j then (31:ℂ) else 0 := by
  by_cases h : i = j
  · subst i
    simp only [← phase_freq,add_neg_cancel]
    simp [phase,phi]
  rw [if_neg h]
  have he (k : ℕ) : phase (gridFreq i) (point31 k) * phase (-gridFreq j) (point31 k) =
      Complex.exp (turn31 (i-j)/2) * Complex.exp (turn31 (i-j))^k := by
    rw [phase,phase,← Complex.exp_add,← Complex.exp_nat_mul,← Complex.exp_add]
    unfold phi turn31 point31 gridFreq
    push_cast
    congr 1
    ring
  simp only [he,← Finset.mul_sum]
  rw [rotor31 (i-j) (sub_ne_zero.mpr h) (by simp [modes] at hi hj; rw [abs_lt]; omega),mul_zero]

theorem read31_poly {j : ℤ} (hj : j ∈ modes) (c : ℤ → ℂ) :
    read31 (polynomial c) j = c j := by
  unfold read31 polynomial
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem j hj]
  · rw [ortho31 hj hj,if_pos rfl,mul_div_cancel_right₀ _ (by norm_num : (31:ℂ) ≠ 0)]
  intro i hi h
  rw [ortho31 hi hj,if_neg h,mul_zero]

theorem coeff_explicit {j : ℤ} (hj : j ∈ modes) :
    coeff j = read31 (fun s => ↑(principal s)) j := by
  rw [← read31_poly hj coeff]
  congr 1
  exact funext fun s => (principal_spectrum.choose_spec s).symm

theorem fast_explicit (W : Basis) {j : ℤ} (hj : j ∈ modes) :
    W.data.fast j = read31 (fun s => ↑(fastPart W.x W.y s)) j := by
  rw [← read31_poly hj W.data.fast]
  congr 1
  exact funext (fast_part_spectrum W.x W.y).choose_spec

end Interpolation

end PlanarLJ.Spectral
