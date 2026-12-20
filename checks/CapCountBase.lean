import CapPushSum
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
namespace Count
open Push Classical

/-- The interior angle, in units of π, credited to the given site by a good face. -/
def angleAt (x : Pt) (t : Triple) :=
  (if x = t.1 then ratio t.1 t.2.1 t.2.2 else 0) +
  (if x = t.2.1 then ratio t.2.1 t.2.2 t.1 else 0) +
  (if x = t.2.2 then ratio t.2.2 t.1 t.2.1 else 0)

def Complete (X : Config ℝ) (x : Pt) : Prop := (∑ t ∈ triples X, angleAt x t) = 2

def bad (X : Config ℝ) := X.toFinset.filter fun x => ¬Complete X x

def count (Z : Layer) (f : Pt → ℝ) := Z.ε * ∑ x ∈ bad Z.X, f (Z.point x)

def endFlux (Z : Layer) (F : Pt → ℂ) (t : Triple) :=
  (testPair (F (Z.point t.1)) (Push.asComplex t.2.1 - Push.asComplex t.2.2) +
    testPair (F (Z.point t.2.1)) (Push.asComplex t.2.2 - Push.asComplex t.1) +
    testPair (F (Z.point t.2.2)) (Push.asComplex t.1 - Push.asComplex t.2.1)) / 2

def Limit (Y : ℕ → Layer) (Λ : Measure Pt) : Prop :=
  ∀ f : Pt → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun j => count (Y j) f) atTop (𝓝 (∫ p, f p ∂Λ))

def Flux (Z : Layer) : Prop :=
  ∀ F : Pt → ℂ, Z.ε * (∑ t ∈ triples Z.X, endFlux Z F t) ≤
    1.02 * count Z (fun p => ‖F p‖)

end Count

end PlanarLJ.Cap
