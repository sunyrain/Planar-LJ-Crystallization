import SignEnvelope
import SignLapBounds
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

def Tracks (B : Bulk ℝ) (p : ProfileJet) : Prop :=
  ∀ (b cut : Bool) (j : ℕ) (s : ℝ), j ≤ 2 → 0 < s →
    |p b cut j s - (lapJet B b j s + trigModel B b cut j s)| ≤ waveError s j

end Interpolation

end PlanarLJ.Spectral
