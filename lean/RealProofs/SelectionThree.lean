import GlueBridge
import ContactStrength
import SharpMargin
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

/-- The real statement with the packing estimate proved and the rectangle
deduced from the comparison. Each still needed input is explicit. -/
theorem selection_three
    (kernel : ∀ B : Bulk ℝ, B.correct → Nonempty (Comparison B Real.sqrt))
    (poly : ∀ B : Bulk ℝ, B.correct → sharpBulk B →
      ∀ S : Surface ℝ, S.correct B Real.sqrt → PolygonTests18 B S.c)
    (profiles : ∀ B : Bulk ℝ, B.correct → sharpBulk B → ∀ F : ℕ → ℝ,
      (∀ n, minimum B n (F n)) → ∀ S : Surface ℝ, S.correct B Real.sqrt →
      ProfilesAvailable B Real.sqrt S F) : RealTarget := by
  apply real_selection packing_eleven kernel _ poly profiles
  intro B hb _ c hc
  obtain ⟨K⟩ := kernel B hb
  exact rectangle_direct hb K hc

end PlanarLJ.RealCheck
