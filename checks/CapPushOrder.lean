import CapPushSolid
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

def Mixed (χ : Pt → ℝ) (p n : Pt) := ∀ δ : ℝ, 0 < δ →
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ A B : Set Pt, MeasurableSet A → MeasurableSet B →
    A ⊆ Metric.closedBall p r → B ⊆ Metric.closedBall p r →
    (∀ x ∈ A, ∀ y ∈ B, 0 ≤ dot n (x-y)) →
    (∫ x in A, χ x) * (∫ y in B, 1 - χ y) ≤ δ*r^4

def Pure (χ : Pt → ℝ) (p : Pt) (d : ℝ) := ∀ δ : ℝ, 0 < δ →
  ∀ᶠ r in 𝓝[>] (0:ℝ), (∫ x in Metric.closedBall p r, |χ x-d|) ≤ δ*r^2

def PurePhase (z : Pt → Pt) (p u : Pt) := ∀ δ : ℝ, 0 < δ →
  ∀ᶠ r in 𝓝[>] (0:ℝ), (∫ x in Metric.closedBall p r,
    dist (z x) (scale (solid z x) u)) ≤ δ*r^2

end Chain
end PlanarLJ.Cap.Push
