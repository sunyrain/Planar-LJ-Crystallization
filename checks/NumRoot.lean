import NumFold
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- One exponential per denominator. Integer powers and exact reduction
of the numerator give the other angles. -/
def phaseB (d : ℕ) (m : ℤ) :=
  (BallC.smul (πB.divNat d) BallC.I).exp.power ((m%(2*(d:ℤ))).toNat)

def wave (t : ℝ) := Complex.exp (↑t * Complex.I)

theorem phase_ok {d : ℕ} (hd : 0 < d) (m : ℤ) :
    (phaseB d m).Holds (wave (Real.pi/d*m)) := by
  have ha : |Real.pi/d| ≤ 512 := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith [Real.pi_lt_four]
  have he := (BallC.has_I.smul (pi_ok.divNat hd)).exp (by simpa [norm_mul,abs_div] using ha)
  let k := m / (2*(d:ℤ))
  let r := (m%(2*(d:ℤ))).toNat
  have hr : (r:ℝ) + 2*d*(k:ℝ) = m := by
    have h : (r:ℤ) + 2*d*k = m := by
      unfold r k
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),Int.emod_add_mul_ediv]
    exact_mod_cast h
  have hne : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hrc : (r:ℂ) + 2*d*(k:ℂ) = m := by exact_mod_cast hr
  have h : wave (Real.pi/d*m) = Complex.exp (↑(Real.pi/d)*Complex.I)^r := by
    rw [wave,← Complex.exp_nat_mul,← mul_one (Complex.exp (↑r * _)),
      ← Complex.exp_int_mul_two_pi_mul_I k,← Complex.exp_add]
    push_cast
    rw [← hrc]
    congr 1
    field_simp
  rw [h]
  exact he.power r

theorem wave_mul (t u : ℝ) : wave (t+u) = wave t * wave u := by
  rw [wave,wave,wave,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem wave_sin (t : ℝ) : (wave t).im = Real.sin t := by simp [wave]
theorem wave_cos (t : ℝ) : (wave t).re = Real.cos t := by simp [wave]

def circleB (k : ℕ) (a : ℤ) := (phaseB 62 (2*k+1)).mul (phaseB 36 (-a))

theorem circle_ok (k : ℕ) (a : ℤ) :
    (circleB k a).Holds (wave (φ a (point31 k))) := by
  have he := (phase_ok (by decide : 0 < 62) (2*k+1)).mul (phase_ok (by decide : 0 < 36) (-a))
  rw [← wave_mul] at he
  convert he using 2
  unfold φ point31
  push_cast
  ring

def rotorB (j : ℤ) (k : ℕ) := phaseB 31 (-j*(2*k+1))

theorem rotor_ok (j : ℤ) (k : ℕ) :
    (rotorB j k).Holds (phase (-gridFreq j) (point31 k)) := by
  have he : phase (-gridFreq j) (point31 k) =
      wave (Real.pi/↑(31:ℕ)*↑(-j*(2*(k:ℤ)+1))) := by
    unfold phase phi wave gridFreq point31
    push_cast
    congr 1
    ring
  rw [he]
  exact phase_ok (by decide) _

end Interpolation

end PlanarLJ.Spectral
