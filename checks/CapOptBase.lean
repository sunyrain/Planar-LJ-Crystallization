import CapCalSupply
import CapKnotDrive
import CapSliceHex
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Optimum

open Smooth Knothe Body Slice Calibration
open scoped ContDiff
variable {E K : Set Pt} {τ a b s t r : ℝ} {T R L : Pt → Pt} {g w f : Pt → ℝ} {u v : Pt}

/-- A one-body optimum, expressed using bounded vector fields with
an integrable distributional lower bound on their divergence. -/
structure Sharp (E K : Set Pt) (τ : ℝ) : Prop where
  source : Source E
  target : Hex K
  pos : 0 < τ
  area : volume.real K = τ^2 * volume.real E
  ceiling : ∀ {T : Pt → Pt} {g : Pt → ℝ}, Measurable T → (∀ p, T p ∈ K) →
    Integrable g → Calibration.Weak T g → (∫ p in E, g p) ≤ 2*τ*volume.real E

end Optimum

end PlanarLJ.Cap
