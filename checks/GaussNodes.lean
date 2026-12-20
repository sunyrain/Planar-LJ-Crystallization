import GaussPoly
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

def coeff := principal_spectrum.choose

def shifted (n : ℝ) (j : ℤ) := coeff j * phase (gridFreq j) n

theorem freq_band {j : ℤ} (hj : j ∈ modes) : |gridFreq j| ≤ 5/6 := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
  have h : (-15:ℝ) ≤ j := by exact_mod_cast h₁
  have h' : (j:ℝ) ≤ 15 := by exact_mod_cast h₂
  rw [gridFreq,abs_le]
  constructor <;> linarith

theorem shifted_sum (n x : ℝ) :
    ∑ j ∈ modes, shifted n j * phase (gridFreq j) x = (principal (n+x):ℂ) := by
  rw [principal_spectrum.choose_spec]
  apply Finset.sum_congr rfl
  intro j _
  rw [phase_sum,shifted,mul_assoc]
  rfl

theorem cancellations {n : ℝ} (hn : Node n) :
    ∑ j ∈ modes, shifted n j = 0 ∧ ∑ j ∈ modes, shifted n j * phi (gridFreq j) = 0 := by
  obtain ⟨hv,hd⟩ := principal_node hn
  constructor
  · simpa [phase,phi,hv] using shifted_sum n 0
  have h : HasDerivAt (fun s => (principal s:ℂ))
      (∑ j ∈ modes, shifted n j * phi (gridFreq j)) n := by
    rw [show (fun s => (principal s:ℂ)) =
        (fun s => ∑ j ∈ modes, coeff j * phase (gridFreq j) s) from
      funext principal_spectrum.choose_spec]
    apply HasDerivAt.fun_sum
    intro j _
    have he := ((((hasDerivAt_id' n).ofReal_comp.const_mul (phi (gridFreq j))).cexp).const_mul
      (coeff j))
    simpa [shifted,phase,mul_assoc] using he
  simpa only [Complex.ofReal_zero] using h.unique hd.ofReal_comp

def rationalL (n s : ℝ) := ∑ j ∈ modes, shifted n j * firstDiff (gridFreq j) (s-n)
def rationalC (n s : ℝ) := ∑ j ∈ modes, shifted n j * secondDiff (gridFreq j) (s-n)

/-- The two actual columns, with integral values also at a removable pole. -/
theorem principal_columns {n : ℝ} (hn : Node n) (s : ℝ) :
    (↑(s-n):ℂ) * rationalL n s = ↑(principal s) ∧
    (↑(s-n):ℂ)^2 * rationalC n s = ↑(principal s) := by
  have h := rational_columns modes (shifted n) gridFreq
    (cancellations hn).1 (cancellations hn).2 (s-n)
  rw [shifted_sum,add_sub_cancel] at h
  exact h

theorem principal_quotients {n s : ℝ} (hn : Node n) (hs : s ≠ n) :
    rationalL n s = ↑(principal s) / ↑(s-n) ∧
    rationalC n s = ↑(principal s) / (↑(s-n):ℂ)^2 := by
  have hx : (↑(s-n):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hs)
  rw [eq_div_iff hx,eq_div_iff (pow_ne_zero 2 hx),mul_comm (rationalL _ _),
    mul_comm (rationalC _ _)]
  exact principal_columns hn s

theorem principal_at_node {n : ℝ} (hn : Node n) :
    rationalL n n = 0 ∧ rationalC n n =
      ∑ j ∈ modes, shifted n j * (phi (gridFreq j)^2/2) := by
  simp only [rationalL,rationalC,sub_self,(diff_at_node _).1,(diff_at_node _).2,
    (cancellations hn).2,and_self]

end PlanarLJ.Spectral
