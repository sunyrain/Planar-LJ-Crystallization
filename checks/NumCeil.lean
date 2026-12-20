import NumLaplace
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace BallR

def grid (n : ℕ) : ℝ := (n:ℝ)/scale
def exactGrid (n : ℕ) : BallR := ⟨n,0⟩
/-- The iteration is only a proposal. An integer square comparison
certifies every result, including the case of zero input. -/
def rootGuess (n : ℕ) : ℕ → ℕ
  | 0 => 2^(n.log2/2+1)
  | j+1 => let x := rootGuess n j; (x+n/x)/2

def ceilingRoot (n : ℕ) :=
  let u := rootGuess n 8 + 1
  if n ≤ u^2 then u else n

theorem root_spec (n : ℕ) : n ≤ (ceilingRoot n)^2 := by
  dsimp only [ceilingRoot]
  split
  · assumption
  exact Nat.le_self_pow (by decide) n

def upperRoot (a : BallR) := ceilingRoot (a.mag*scale)

theorem grid_ok (n : ℕ) : (exactGrid n).Holds (grid n) := by
  simp [Holds,grid,exactGrid,div_mul_cancel₀ _ positive.ne']

theorem sqrt_upper {a : BallR} {x : ℝ} (h : a.Holds x) :
    Real.sqrt x ≤ grid a.upperRoot := by
  have hu : (a.mag:ℝ)*scale ≤ (a.upperRoot:ℝ)^2 := by
    exact_mod_cast root_spec (a.mag*scale)
  rw [Real.sqrt_le_iff,grid,div_pow,le_div_iff₀ (pow_pos positive _)]
  refine ⟨div_nonneg (Nat.cast_nonneg _) positive.le,?_⟩
  rw [sq,← mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (le_abs_self x) positive.le).trans h.magnitude) positive.le) hu

theorem norm_upper {a : BallC} {z : ℂ} (h : a.Holds z) :
    ‖z‖ ≤ grid a.normSq.upperRoot := by
  have he := sqrt_upper h.normSq
  rwa [Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] at he

theorem grid_nonneg (n : ℕ) : 0 ≤ grid n := div_nonneg (Nat.cast_nonneg _) positive.le

theorem mag_le {a : BallR} {x : ℝ} (h : a.Holds x) : |x| ≤ grid a.mag :=
  (le_div_iff₀ positive).mpr h.magnitude

theorem upper {a : BallR} {x : ℝ} (h : a.Holds x) : x ≤ grid a.mag :=
  (le_abs_self _).trans (mag_le h)

end BallR

end Interpolation

end PlanarLJ.Spectral
