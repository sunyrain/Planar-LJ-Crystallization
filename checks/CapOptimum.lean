import CapOptSingle
import CapOptFill
import CapOptRotate
import CapOptGap
import CapKnotMeanFrame
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Optimum

open Smooth Knothe Body Slice Calibration
open scoped ContDiff
variable {E K : Set Pt} {τ a b s t r : ℝ} {T R L : Pt → Pt} {g w f : Pt → ℝ} {u v : Pt}

private theorem central (h : Hex K) (p : Pt) (hp : p ∈ K) : -p ∈ K := by
  rw [← advance_three]
  exact (h.symmetric _).mpr ((h.symmetric _).mpr ((h.symmetric _).mpr hp))

/-- Each one-dimensional marginal has constant transport speed on
its whole essential interval. All directions use one centroid. -/
theorem Sharp.containment (h : Sharp E K τ) :
    ∃ p : Pt, ∀ᵐ x ∂volume.restrict E, τ • (x-p) ∈ K := by
  apply h.source.shape h.target
  intro u hu
  have hr := h.rotate hu
  exact hr.source.center_bound hr.target.compact hr.target.convex
    (central hr.target) hr.pos hr.area hr.speed hr.fill

theorem equality {B : Bulk ℝ} {S : Surface ℝ} (hb : B.correct)
    (hs : S.correct B Real.sqrt) : Continuum.EqualityLaw B S := by
  intro μ _ z G I hz ht he
  obtain ⟨q,E,τ,hq,hp,hv,hu,h⟩ := single_body hb hs hz ht he
  obtain ⟨p,hi⟩ := h.containment
  exact ⟨p,Trace.root q,Trace.root_unit q,phase_copy hq hu hp
    (covered hb hs (Trace.root_unit q) h hv hi)⟩

end Optimum

end PlanarLJ.Cap
