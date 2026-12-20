import CapTriFacet
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Triangulation

open Push Classical
variable {X : Config ℝ} {w : Pt → ℝ} {a b c d : Pt}

/-- A pair of outward darts at the hull. A full turn is allowed
exactly at a single-neighbor site. -/
structure Outer (X : Config ℝ) (w : Pt → ℝ) (a b c : Pt) : Prop where
  first : Edge X w a b
  last : Edge X w a c
  free : ∀ d ∈ X, ¬leftOf a b d ∧ ¬leftOf a d c
  alone : b = c → ∀ d ∈ X, Edge X w a d → d = b

def NoLeft (X : Config ℝ) (a b : Pt) := ∀ d ∈ X, ¬leftOf a b d

def NoRight (X : Config ℝ) (a b : Pt) := ∀ d ∈ X, ¬leftOf a d b

theorem Outer.noLeft (h : Outer X w a b c) : NoLeft X a b :=
  fun d hd => (h.free d hd).1

theorem Outer.noRight (h : Outer X w a b c) : NoRight X a c :=
  fun d hd => (h.free d hd).2

end Triangulation

end PlanarLJ.Cap
