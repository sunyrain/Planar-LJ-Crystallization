import NumPre
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Hints

set_option maxHeartbeats 60000000
set_option maxRecDepth 30000

theorem plus_ok : test true = true := by decide +kernel
theorem minus_ok : test false = true := by decide +kernel

def split {T : Matrix Slot Slot ℝ} (h : Enclosed T) : Split T :=
  ⟨approx h true plus_ok,approx h false minus_ok⟩

end Hints

end Interpolation

end PlanarLJ.Spectral
