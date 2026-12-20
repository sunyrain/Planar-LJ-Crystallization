import SignBendPartition
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Bend

/- Three Taylor centres suffice. The mean-value form retains the same
displacement in every factor on each of the 40 + 18 + 9 subintervals. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
theorem checked :
    partition ⟨false,73102500,99500000,14,24⟩ 40 = true ∧
    partition ⟨false,99500000,131000000,12,24⟩ 18 = true ∧
    partition ⟨false,131000000,171610000,12,24⟩ 9 = true :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Bend

theorem strict_curve {B : Bulk ℝ} {p : ProfileJet} (hb : B.correct) (hp : Tracks B p)
    (s : ℝ) (hl : (855/1000:ℝ)^2 ≤ s) (hr : s ≤ (131/100:ℝ)^2) :
    0 < shortCurve B p s := by
  rw [show (855/1000:ℝ)^2 = markAt 73102500 by norm_num [markAt]] at hl
  rw [show (131/100:ℝ)^2 = markAt 171610000 by norm_num [markAt]] at hr
  rcases le_total s (markAt 99500000) with h|h
  · exact Bend.partition_ok hb hp Bend.checked.1 ⟨hl,h⟩
  rcases le_total s (markAt 131000000) with k|k
  · exact Bend.partition_ok hb hp Bend.checked.2.1 ⟨h,k⟩
  exact Bend.partition_ok hb hp Bend.checked.2.2 ⟨k,hr⟩

theorem short_check {B : Bulk ℝ} {p : ProfileJet} (hb : B.correct) (hp : Tracks B p)
    (s : ℝ) (hl : (855/1000:ℝ)^2 ≤ s) (hr : s ≤ (131/100:ℝ)^2) :
    0 ≤ shortCurve B p s :=
  (strict_curve hb hp s hl hr).le

end Interpolation

end PlanarLJ.Spectral
