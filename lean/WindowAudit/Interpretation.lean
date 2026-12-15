import WindowAudit.Trial
import WindowAudit.Counterexample
import WindowAudit.Local
import WindowAudit.Slide

/-! Translation of the formulas used in the audit, and a separate strictness
    test when the grains are separated by vacuum. -/
noncomputable section
open Finset
namespace WindowAudit

/-- For distinct sites the alpha-parametrized potential agrees with the
    original 12–6 law at physical distance a*r. -/
theorem physical_pair (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    potential (1 / a^6) (r^2) = 1 / (a*r)^12 - 2 / (a*r)^6 := by
  unfold potential
  field_simp

theorem actual_bulk : bulk alphaStar = -(Z6^2)/(2*Z12) := by
  rw [optimal_dilation]
  simp

/-- If 3/2 is read literally, consecutive lattice rows have the wrong distance. -/
theorem wrong_row_height :
    d2 (0,0) (1/2,3/2) = 5/2 ∧ d2 (0,0) (1/2,b) = 1 := by
  simp only [d2]
  exact ⟨by norm_num,by nlinarith [bsq]⟩

/-- Algebraic comparison only. The perimeter lower bounds for the pieces
    and recovery of the one-crystal energy are separate geometric inputs. -/
theorem gap_for_vacuum {A a c : ℝ} (hA : 0 < A) (ha : 0 < a) (hc : 0 < c) :
    2 * Real.sqrt (A*(a+c)) < 2 * Real.sqrt (A*a) + 2 * Real.sqrt (A*c) := by
  have h1 := Real.sqrt_pos.mpr (mul_pos hA ha)
  have h2 := Real.sqrt_pos.mpr (mul_pos hA hc)
  have h := Real.sqrt_nonneg (A*(a+c))
  nlinarith [Real.sq_sqrt (mul_pos hA (add_pos ha hc)).le,
    Real.sq_sqrt (mul_pos hA ha).le,Real.sq_sqrt (mul_pos hA hc).le,
    mul_pos h1 h2]

/-- The pointwise inequality used in the equality argument of §8.3. -/
theorem selection_step {P₀ σ T τ F G : ℝ} (hT : 0 ≤ T) (hm : τ ≤ 1/8)
    (hi : P₀ + T/6 ≤ F) (he : σ ≤ P₀ + τ*T)
    (limits : F ≤ G) (recovery : G ≤ σ) :
    T = 0 ∧ F = σ ∧ G = σ ∧ P₀ = σ := by
  have z := zero_variation hT (net_cost hT hm hi he) (limits.trans recovery)
  subst T
  simp only [mul_zero,zero_div,add_zero] at *
  exact ⟨True.intro,by linarith,by linarith,by linarith⟩

end WindowAudit
