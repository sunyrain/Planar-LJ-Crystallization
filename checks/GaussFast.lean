import GaussPoly
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

def cof (a : ℤ) (s : ℝ) :=
  ∏ j ∈ residues.erase a, (2*Real.sin (Real.pi/36*(s-j)))^2

def fastC (a : ℤ) (s : ℝ) := 4*(Real.pi/36)^2 * cof a s
def fastL (a : ℤ) (s : ℝ) := 2*(Real.pi/36) * Real.sin (2*(Real.pi/36*(s-a))) * cof a s

theorem fast_cancel {a : ℤ} (ha : a ∈ residues) (s : ℝ) :
    fastC a s * Real.sin (Real.pi/36*(s-a))^2 = (Real.pi/36)^2 * principal s ∧
    fastL a s * Real.sin (Real.pi/36*(s-a)) =
      (Real.pi/36)*principal s*Real.cos (Real.pi/36*(s-a)) := by
  rw [fastC,fastL,cof,principal,← Finset.mul_prod_erase _ _ ha,Real.sin_two_mul]
  constructor <;> ring

theorem fast_spectra {a : ℤ} (ha : a ∈ residues) :
    Trig 15 (fun s => ↑(fastC a s)) ∧ Trig 15 (fun s => ↑(fastL a s)) := by
  have h : Trig 14 (fun s => ↑(cof a s)) := by
    have hh := trig_product (residues.erase a)
    rw [Finset.card_erase_of_mem ha,show residues.card = 15 by decide] at hh
    exact hh
  have hC : Trig 1 (fun _ => Complex.ofReal (4*(Real.pi/36)^2)) := by
    simpa only [zero_mul,add_zero] using trig_three (Complex.ofReal (4*(Real.pi/36)^2)) 0 0
  have hL : Trig 1 (fun s =>
      Complex.ofReal (2*(Real.pi/36) * Real.sin (2*(Real.pi/36*(s-a))))) := by
    let q := (↑(Real.pi/36):ℂ)*Complex.I
    convert trig_three 0 (-q*phase (1/18) (-a)) (q*phase (-1/18) (-a)) using 1
    funext s
    rw [Complex.ofReal_mul,Complex.ofReal_sin,Complex.sin,← (phase_pair (s-a)).1,
      ← (phase_pair (s-a)).2,sub_eq_add_neg s,phase_sum,phase_sum]
    unfold q
    push_cast
    ring
  constructor
  · simp only [fastC,Complex.ofReal_mul] at *
    exact hC.mul h
  · simp only [fastL,Complex.ofReal_mul] at *
    exact hL.mul h

end PlanarLJ.Spectral
