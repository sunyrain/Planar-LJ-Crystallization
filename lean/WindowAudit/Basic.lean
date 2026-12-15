import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! Atomic coordinates use the Euclidean squared distance explicitly.
    Area is the standard product Lebesgue measure on ℝ × ℝ. -/

noncomputable section
open Finset MeasureTheory
namespace WindowAudit

abbrev P := ℝ × ℝ
abbrev Z := ℤ × ℤ
abbrev Edge := P × P

def d2 (a b : P) : ℝ := (a.1 - b.1)^2 + (a.2 - b.2)^2
def lengthE (e : Edge) : ℝ := Real.sqrt (d2 e.1 e.2)

theorem d2_symm (a b : P) : d2 a b = d2 b a := by unfold d2; ring
@[simp] theorem d2_self (a : P) : d2 a a = 0 := by simp [d2]
theorem d2_nonneg (a b : P) : 0 ≤ d2 a b := by unfold d2; positivity
theorem lengthE_sq (a b : P) : lengthE (a,b) ^ 2 = d2 a b :=
  Real.sq_sqrt (d2_nonneg _ _)

def nearUnit (e : Edge) : Prop := 98/100 ≤ lengthE e ∧ lengthE e ≤ 102/100
def strained (δ : ℝ) (e : Edge) : Prop := δ < |lengthE e - 1|

/-- The sixfold orientation estimate at surface order, with T nonnegative. -/
theorem net_cost {P₀ σ T τ F : ℝ} (hT : 0 ≤ T) (hm : τ ≤ 1 / 8)
    (hi : P₀ + T / 6 ≤ F) (he : σ ≤ P₀ + τ * T) :
    σ + T / 24 ≤ F := by
  nlinarith [mul_le_mul_of_nonneg_right hm hT]

/-- Conditional on the energy bounds. No compactness or recovery theorem is assumed proved. -/
theorem zero_variation {σ T F : ℝ} (hT : 0 ≤ T)
    (lower : σ + T / 24 ≤ F) (upper : F ≤ σ) : T = 0 := by linarith

end WindowAudit
