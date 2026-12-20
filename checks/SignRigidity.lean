import SignGram
import SignSharp
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {B : Bulk ℝ}

/-- A nonzero weight on a site forces strict positive definiteness. -/
theorem strict_positive (hb : B.correct) (X : Config ℝ) (a : Pt → ℝ)
    (ha : ∃ x ∈ X, a x ≠ 0) :
    0 < quadratic X (fun x y => (exactKernel hb).H B (d2 x y)) a :=
  let h := actual_law hb
  let hp := actual_tracks hb
  gram_strict hb (comparisonKernel hb) (density_cont h (signs hb))
    (density_dense h hp (signs hb) (compact_strict h hp)) X a ha

/-- Concrete existence in the original real model. -/
theorem real_witness : ∃ B : Bulk ℝ, B.correct ∧ Nonempty (Comparison B Real.sqrt) ∧
    sharpBulk B := by
  obtain ⟨B,hb⟩ := bulkExists realField
  exact ⟨B,hb,comparison hb,sharp_bulk hb⟩

end Interpolation

end PlanarLJ.Spectral
