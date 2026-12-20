import CapTraceEnergy
import CapPushTrace
import CapSquare
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Trace

open Classical Metric
variable {B : Bulk ℝ} {c : Pt → ℝ} {Y : ℕ → Layer} {μ : Measure Pt} {A D : Set Pt}
  {q : ℝ}

open Smooth Push.Chain

variable {z : Pt → Pt} {G : Gradient μ z} {K : Set Pt} {C : ℝ}

/-- The half-space, the crystal orientation, and the unit square
density use a common measurable frame at perimeter almost every point. -/
theorem regular [IsFiniteMeasure μ] (I : Interface G) (hs : Profile K C z)
    (hz : Integrable z) : Regular I := by
  have hf := (bounded_parts hs hz).2.2
  filter_upwards [I.viewing_trace hs hz,I.jump,I.ae_flat hf I.x.integrable,
    I.ae_flat hf I.y.integrable] with x hh hj hx hy
  exact ⟨hj.normal,hh hj.normal,I.density hs hz (hh hj.normal)
    (viewing_normal _ _ hj.normal) hj hx hy⟩

end Trace

end PlanarLJ.Cap
