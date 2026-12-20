import GaussNodes
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

abbrev Mode := ↥modes

/-- The two trigonometric parts and a summable list of rational columns.
Amplitudes are at the physical energy scale. Zero entries may pad the tail. -/
structure Coefficients where
  fast : ℤ → ℂ
  slow : ℤ → ℂ
  n : ℕ → ℝ
  l : ℕ → ℂ
  c : ℕ → ℂ
  hl : Summable (fun i => ‖l i‖)
  hc : Summable (fun i => ‖c i‖)

namespace Coefficients
variable (W : Coefficients)

def pieces : ℕ × Mode → Segment
  | (0,j) => Segment.point 0.54 (gridFreq j) (W.fast j) (by norm_num) (freq_band j.2)
  | (1,j) => Segment.point 0.34 (gridFreq j) (W.slow j) (by norm_num) (freq_band j.2)
  | (i+2,j) => Segment.line 0.34 (gridFreq j) (W.n i) (W.l i * shifted (W.n i) j)
    (W.c i * shifted (W.n i) j) (by norm_num) (freq_band j.2)

theorem costs : Summable (fun p => (W.pieces p).cost) := by
  rw [summable_prod_of_nonneg (f := fun p => (W.pieces p).cost) (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  apply (summable_nat_add_iff 2).mp
  simp_rw [tsum_fintype]
  apply summable_sum
  intro j _
  have hh (i : ℕ) : ‖shifted (W.n i) j‖ = ‖coeff j‖ := by
    rw [shifted,norm_mul,phase,phi,mul_right_comm,← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I,mul_one]
  simp only [pieces,Segment.line,Segment.cost,norm_mul,hh]
  exact ((W.hl.mul_right _).mul_right _).add ((W.hc.mul_right _).mul_right _)

def frequencies : Frequencies := series W.pieces W.costs

theorem terms {s : ℝ} (hs : 0 ≤ s) :
    Summable (fun p => (W.pieces p).term s) := by
  have hi : Integrable (fun p : (ℕ × Mode) × ℝ => (W.pieces p.1).amp p.2 *
      atom ((W.pieces p.1).k - Complex.I * (W.pieces p.1).y p.2) s)
      (Measure.count.prod smallMeasure) := W.frequencies.admissible.at_s hs
  exact (integrable_count_iff.mp hi.integral_prod_left).of_norm

def polynomial (d : ℤ → ℂ) (s : ℝ) := ∑ j ∈ modes, d j * phase (gridFreq j) s
def remainder (s : ℝ) (i : ℕ) :=
  W.l i * rationalL (W.n i) s + W.c i * rationalC (W.n i) s

theorem row (i : ℕ) (s : ℝ) :
    ∑' j : Mode, (W.pieces (i+2,j)).term s = atom ↑(0.34:ℝ) s * W.remainder s i := by
  rw [tsum_fintype,remainder,rationalL,rationalC]
  simp only [pieces,Segment.line_term,Finset.mul_sum,← Finset.sum_add_distrib]
  rw [← Finset.sum_coe_sort modes]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem represented {s : ℝ} (hs : 0 ≤ s) :
    W.frequencies.U s =
      (atom ↑(0.54:ℝ) s * polynomial W.fast s +
       atom ↑(0.34:ℝ) s * (polynomial W.slow s + ∑' i, W.remainder s i)).re := by
  rw [frequencies,series_value _ _ hs,(W.terms hs).tsum_prod,← (W.terms hs).prod.sum_add_tsum_nat_add 2]
  simp_rw [W.row,tsum_mul_left]
  rw [Finset.sum_range_succ,Finset.sum_range_one,tsum_fintype,tsum_fintype]
  simp only [pieces,Segment.point_term,polynomial]
  simp_rw [mul_left_comm (W.fast _) (atom _ s),mul_left_comm (W.slow _) (atom _ s),
    ← Finset.mul_sum]
  rw [← Finset.sum_coe_sort modes,← Finset.sum_coe_sort modes]
  congr 1
  ring

end Coefficients

end PlanarLJ.Spectral
