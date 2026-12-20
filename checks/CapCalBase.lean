import CapContinuum
import CapBodyBase
import CapPushResidual
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

/-- Bounded calibration, with no differentiation in the label variable.
All label distances use the Euclidean norm, independently of the
coordinate norm used for the ambient Haar measure. -/
structure Family (c : Pt → ℝ) (κ : ℝ) (F : Pt → Pt → Pt) : Prop where
  nonneg : 0 ≤ κ
  zero : ∀ x, F origin x = origin
  measurable : Measurable (Function.uncurry F)
  smooth : ∀ q, unit q → ContDiff ℝ 1 (F q)
  bound : ∀ K : Set Pt, IsCompact K → ∃ C : ℝ, ∀ q, unit q →
    ∀ x ∈ K, ‖fderiv ℝ (F q) x‖ ≤ C
  body : ∀ q, unit q → ∀ x, wulff c (Rim.axes (Trace.root q) (F q x))
  lip : ∀ p q, unit p → unit q → ∀ x,
    √(norm2 (F p x - F q x)) ≤ κ * √(norm2 (p-q))

def div (F : Pt → Pt → Pt) (q x : Pt) :=
  (fderiv ℝ (F q) x e₁).1 + (fderiv ℝ (F q) x e₂).2

def perp (v : Pt) : Pt := (-v.2,v.1)

theorem unit_perp {v : Pt} (hv : unit v) : unit (perp v) := by
  simpa only [unit,norm2,dot,perp,neg_mul_neg,add_comm] using hv

theorem first_unit : unit e₁ := by norm_num [unit,norm2,dot,e₁]
theorem second_unit : unit e₂ := by norm_num [unit,norm2,dot,e₂]

theorem split_norm {b : Pt} (hb : unit b) (w : Pt) :
    norm2 w = dot b w ^ 2 + dot (perp b) w ^ 2 := by
  simp only [unit,norm2,dot,perp] at hb ⊢
  linear_combination -(w.1^2+w.2^2)*hb

theorem norm_bound {b : Pt} (hb : unit b) (w : Pt) :
    √(norm2 w) ≤ |dot b w| + |dot (perp b) w| := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [split_norm hb]
  nlinarith only [sq_abs (dot b w),sq_abs (dot (perp b) w),
    mul_nonneg (abs_nonneg (dot b w)) (abs_nonneg (dot (perp b) w))]

def price (c : Pt → ℝ) (a v : Pt) := Trace.supportValue c (Rim.axes (Trace.root a) v)

def residual (a b q : Pt) := dot b (q - norm2 q • a)

end PlanarLJ.Cap.Calibration
