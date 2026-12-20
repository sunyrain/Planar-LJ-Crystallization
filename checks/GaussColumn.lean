import GaussSeries
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

theorem phase_sum (t x y : ℝ) : phase t (x+y) = phase t x * phase t y := by
  rw [phase,phase,phase,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem phase_freq (t v x : ℝ) : phase (t+v) x = phase t x * phase v x := by
  simp only [phase,phi,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem atom_param (k y s : ℝ) :
    atom (k - Complex.I*y) s = atom k s * phase y s := by
  rw [atom,atom,phase,phi,← Complex.exp_add]
  push_cast
  congr 1
  ring

namespace Segment

def point (k t : ℝ) (a : ℂ) (hk : 0.34 ≤ k ∧ k ≤ 0.54) (ht : |t| ≤ 5/6) : Segment :=
  ⟨k,t,0,0,a,0,hk,by simpa using ht⟩

def line (k t n : ℝ) (l c : ℂ) (hk : 0.34 ≤ k ∧ k ≤ 0.54) (ht : |t| ≤ 5/6) :
    Segment := ⟨k,0,t,n,l*phi t,c*(phi t)^2,hk,by simpa using ht⟩

theorem point_term (k t s : ℝ) (a : ℂ) (hk : 0.34 ≤ k ∧ k ≤ 0.54) (ht : |t| ≤ 5/6) :
    (point k t a hk ht).term s = a * (atom k s * phase t s) := by
  unfold term
  rw [smallMeasure,← intervalIntegral.integral_of_le zero_le_one]
  simp [point,amp,y,atom_param,show phase t 0 = 1 by simp [phase]]

theorem line_term (k t n s : ℝ) (l c : ℂ) (hk : 0.34 ≤ k ∧ k ≤ 0.54) (ht : |t| ≤ 5/6) :
    (line k t n l c hk ht).term s =
    atom k s * (l * firstDiff t (s-n) + c * secondDiff t (s-n)) := by
  have hi : Integrable (fun u : ℝ => phi t * phase (t*u) (s-n)) smallMeasure :=
    Continuous.integrableOn_Ioc (by unfold phase phi; fun_prop)
  have hj : Integrable (fun u : ℝ => (phi t)^2*(1-(u:ℂ))*phase (t*u) (s-n)) smallMeasure :=
    Continuous.integrableOn_Ioc (by unfold phase phi; fun_prop)
  rw [term,firstDiff,secondDiff,← integral_const_mul,← integral_const_mul c,
    ← integral_add (hi.const_mul _) (hj.const_mul _),← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  simp only [line,amp,y,zero_add,atom_param,sub_eq_add_neg s n,phase_sum]
  ring

end Segment

end PlanarLJ.Spectral
