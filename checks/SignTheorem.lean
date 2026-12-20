import SignSelection
import CapCountComplete
import CapCountDisk
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {B : Bulk ℝ} {S : Surface ℝ} {F : ℕ → ℝ}

/-- Both supplementary claims about incomplete stars. The first
estimate is uniform over discs, translations and particle numbers.
The second uses every joint alignment, including every subsequential
limit of the original count in those same coordinates. The same
alignment gives local energy convergence for each Lipschitz test. -/
def DefectConclusions (B : Bulk ℝ) (S : Surface ℝ) (F : ℕ → ℝ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (X : Config ℝ), admissible N X → energy B X = F N →
    ∀ (p x : Pt) (ρ : ℝ), 0 ≤ ρ →
      Count.raw N p X (fun t => if d2 t x ≤ ρ^2 then 1 else 0) ≤ C*(ρ + 1/√(N:ℝ))) ∧
  ∀ X, GroundSequence B F X → ∀ (h : ℕ → ℕ) (p : ℕ → Pt) (u : Pt),
    StrictMono h → unit u → JointLebesgue B S X h p u → Count.DensityLaw B S X h p u

theorem incomplete_stars (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hm : ∀ n, minimum B n (F n)) : DefectConclusions B S F := by
  have he : expansion B Real.sqrt S F := by
    unfold expansion
    apply limit_iff.mpr
    simpa only [natR_real] using (single_crystal hb hs hm).2.1
  exact ⟨⟨Count.countC B,Count.countC_pos hb,fun _ _ hx hf p x _ hr =>
    Count.raw_disk hb (exact_margin hb) hm hx hf p x hr⟩,
    fun _ hx _ _ _ hi hu ha => Count.density hb (exact_margin hb) hs hm he hx hi hu ha⟩

/-- The real-number statement of Theorem 1, including the additional
density assertions and local energy limit beyond RealTarget. -/
theorem theorem_one :
    ∃ (B : Bulk ℝ) (S : Surface ℝ) (F : ℕ → ℝ), B.correct ∧ S.correct B Real.sqrt ∧
      (∀ n, minimum B n (F n)) ∧ RealConclusions B S F ∧ DefectConclusions B S F := by
  obtain ⟨B,S,F,hb,hs,hm,hc⟩ := real_target
  exact ⟨B,S,F,hb,hs,hm,hc,incomplete_stars hb hs hm⟩

end Interpolation

end PlanarLJ.Spectral
