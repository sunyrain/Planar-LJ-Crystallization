import CapDegree
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Analysis PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

/-- The total bond penalty on the three sides, counted once each. -/
def strain (t : Triple) :=
  penal Real.sqrt (d2 t.1 t.2.1) + penal Real.sqrt (d2 t.2.1 t.2.2) +
    penal Real.sqrt (d2 t.2.2 t.1)

theorem strain_nonneg (t : Triple) : 0 ≤ strain t := by
  unfold strain penal
  positivity

end PlanarLJ.Cap
