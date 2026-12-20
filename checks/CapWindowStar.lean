import CapStokesForms
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Window
open Push

/-- A single starting edge and forward continuation suffice. We do
not need to number the neighbours or choose a global orientation. -/
structure Star (X : Config ℝ) (δ : ℝ) (a : Pt) : Prop where
  start : ∃ b ∈ X, bond a b
  extend : ∀ b ∈ X, bond a b → ∃ c, GoodTriple X a b c ∧ strain (a,b,c) ≤ δ^2

def Regular (X : Config ℝ) (δ L : ℝ) (u : Pt) : Prop :=
  ∀ a ∈ X, d2 a u ≤ L^2 → Star X δ a

end PlanarLJ.Cap.Window
