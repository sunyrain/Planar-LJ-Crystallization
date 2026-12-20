import CapKnotSix
import CapSliceMotion
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Knothe
open Smooth Quant Slice
open Body
open scoped ContDiff

variable {E K : Set Pt} {g l : ℝ → ℝ} {a b τ : ℝ} {w : Pt → ℝ}
  {T L R : Pt → Pt} {u v : Pt} {t : ℝ}

/-- The moving target is evaluated at fixed horizontal and vertical
ranks. Only its right endpoint and the inverse vertical distribution
move. -/
theorem sectorDraw_move (K : Set Pt) (t : ℝ) (r : Pt) :
    sectorDraw (moving K t) r =
      ((1-r.1)*(Real.sqrt 3 * |Y K r.2 t|) + r.1 * X K r.2 t,Y K r.2 t) := by
  refine Prod.ext ?_ rfl
  change Real.sqrt 3 * |Y K r.2 t| + rows K t (Y K r.2 t) * r.1 =
    (1-r.1)*(Real.sqrt 3 * |Y K r.2 t|) + r.1 * X K r.2 t
  unfold X right rows
  ring

namespace Fan.Equal
variable {C : Fan} (h : C.Equal E)
include h

theorem moving_drives (hk : Hex K) (ht : 0 < τ) (he : volume.real K = τ^2 * volume.real E)
    (t : ℝ) : Drives E τ (C.field E (sectorDraw (moving K t))) :=
  h.drives (hk.moved t) ht ((moving_area K t).trans he)

theorem moving_mem (hk : Hex K) (t : ℝ) (p : Pt) :
    C.field E (sectorDraw (moving K t)) p ∈ moving K t :=
  h.mem (hk.moved t) p

end Fan.Equal

end PlanarLJ.Cap.Knothe
