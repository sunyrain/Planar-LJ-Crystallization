import CapKernel
import Mathlib.Topology.MetricSpace.Contracting
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

open scoped NNReal

/-- On the two product spaces use the maximum norm across the two sides.
finite solves the fast system for a prescribed tail. feedback returns the
new tail after moving the two direct unknowns to the left. fixedMass
accounts for the prescribed C₀ column outside the adjustable vector. -/
structure Blocks (X Y : Type) [NormedAddCommGroup X] [NormedAddCommGroup Y] where
  finite : Y → X
  feedback : X → Y → Y
  fixedMass : ℝ := 0
  base : ‖finite 0‖ + fixedMass ≤ 1.294
  solve : ∀ u v, ‖finite u - finite v‖ ≤ (16.16+3.89)*376*‖u-v‖
  move : ∀ x x' y y', ‖feedback x y - feedback x' y'‖ ≤
    (0.000000000245 + 7/10^15)*‖x-x'‖ + (2.5/10^8)*‖y-y'‖
  fixed : ‖feedback 0 0‖ ≤ 0.0014365*(1.27/10^7)+1.1/10^28 +
    (0.000000000245 + 7/10^15)*fixedMass

namespace Blocks
variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y] (A : Blocks X Y)

def step (w : Y) := A.feedback (A.finite w) w

def ratio : ℝ≥0 := ⟨1.873/10^6,by norm_num⟩

theorem contraction : ContractingWith ratio A.step := by
  refine ⟨by exact_mod_cast (show (ratio:ℝ) < 1 from by norm_num [ratio]),?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [dist_eq_norm,step]
  have hm := A.move (A.finite u) (A.finite v) u v
  have hs := A.solve u v
  change _ ≤ 1.873/10^6 * ‖u-v‖
  linarith only [hm,hs,norm_nonneg (u-v)]

theorem source_bound : ‖A.step 0‖ ≤ 4.99475/10^10 := by
  have h := A.move (A.finite 0) 0 0 0
  rw [sub_zero,sub_zero,norm_zero] at h
  have he := norm_le_norm_sub_add (A.step 0) (A.feedback 0 0)
  unfold step at he ⊢
  linarith only [A.base,h,he,A.fixed]

variable [CompleteSpace Y]

/-- The coefficients are obtained at a genuine fixed point, including
the correction on the fast block. The bounds use the printed norm < 1.294. -/
theorem solve_all : ∃ w : Y, A.step w = w ∧ ‖w‖ < 5/10^10 ∧
    ‖A.finite w - A.finite 0‖ < 3.77/10^6 ∧ ∀ v, A.step v = v → v = w := by
  let w := ContractingWith.fixedPoint A.step A.contraction
  have h : ‖w‖ < 5/10^10 := by
    have hp := A.contraction.dist_fixedPoint_le 0
    rw [dist_zero_left,dist_zero_left] at hp
    apply lt_of_le_of_lt hp
    rw [div_lt_iff₀ A.contraction.one_sub_K_pos]
    change _ < _ * (1-(1.873/10^6:ℝ))
    linarith only [A.source_bound]
  refine ⟨w,A.contraction.fixedPoint_isFixedPt,h,?_,fun _ hv => A.contraction.fixedPoint_unique hv⟩
  have h' := A.solve w 0
  rw [sub_zero] at h'
  linarith only [h,h']

end Blocks

end PlanarLJ.Spectral
