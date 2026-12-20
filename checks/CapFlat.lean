import CapPushGradient
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Push.Chain

open Smooth Classical
variable {μ : Measure Pt} {f g : Pt → ℝ} {x v : Pt} {K C : ℝ}

/-- First-order integral oscillation at a fixed point, with the linear
scale of a planar interface instead of the area of a ball. -/
def Flat (μ : Measure Pt) (f : Pt → ℝ) (t : Pt) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0:ℝ),
    (∫ u in Metric.closedBall t r, |f u - f t| ∂μ) ≤ δ*r

def LinearGrowth (μ : Measure Pt) (t : Pt) :=
  ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 < r → μ.real (Metric.closedBall t r) ≤ K*r

def Differentiates (μ : Measure Pt) (f : Pt → ℝ) (t : Pt) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0:ℝ),
    (∫ u in Metric.closedBall t r, |f u - f t| ∂μ) ≤ δ*μ.real (Metric.closedBall t r)

theorem LinearGrowth.flat (hg : LinearGrowth μ x) (hd : Differentiates μ f x) :
    Flat μ f x := by
  obtain ⟨K,hK,hg⟩ := hg
  intro δ hd'
  filter_upwards [self_mem_nhdsWithin,hd (δ/K) (by positivity)] with r hr h
  exact h.trans ((mul_le_mul_of_nonneg_left (hg r hr) (by positivity : 0 ≤ δ/K)).trans_eq
    (by field_simp))

end Push.Chain

end PlanarLJ.Cap
