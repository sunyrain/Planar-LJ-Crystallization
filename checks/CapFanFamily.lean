import CapFanMesh
import CapPushField
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open Push Triangulation

theorem Confined.family {B : Bulk ℝ} {h : ℕ → ℕ} {Y : ℕ → Layer} {e : ℝ}
    (hy : Confined B h Y e) : ∃ R, Mesh.Family R Y := by
  choose w hw using fun j => exists_regular (Y j).X
  refine ⟨fun j => Triangulation.mesh (Y j).X (w j),?_,Eventually.of_forall fun j => mesh_pointed _ _⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (1+editsLimit B)
  filter_upwards [hy.control,eventually_ge_atTop k] with j hc hj
  apply mesh_valid (hw j) (Y j).sep.1
  have hj' : (k : ℝ) ≤ h j := by exact_mod_cast hj.trans (PlanarLJ.Analysis.grows hy.grows j)
  exact_mod_cast (show (1:ℝ) < (Y j).X.length by linarith only [hk,hj',hc.2.2.2.1])

end PlanarLJ.Cap
