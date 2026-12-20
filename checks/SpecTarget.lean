import SpecBridge
import SpecContraction
import CapProof
open PlanarLJ.Model PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral

/-- The interval hypotheses have no Comparison or positivity premise. -/
theorem comparison_of_witness {B : Bulk ℝ} (hb : B.correct) (h : Nonempty (Witness B)) :
    Nonempty (Comparison B Real.sqrt) := h.elim fun J => ⟨J.comparison hb⟩

/-- Historical reduction using the original subdivision. The direct
proof in SignFinal uses the adaptive Taylor tests on the exact kernel. -/
theorem selection_from_spectrum
    (spec : ∀ B : Bulk ℝ, B.correct → Nonempty (Witness B))
    (profiles : ∀ B : Bulk ℝ, B.correct → sharpBulk B → ∀ F : ℕ → ℝ,
      (∀ n, minimum B n (F n)) → ∀ S : Surface ℝ, S.correct B Real.sqrt →
      ProfilesAvailable B Real.sqrt S F) : RealTarget :=
  selection_two (fun B hb => comparison_of_witness hb (spec B hb)) profiles

end PlanarLJ.Spectral
