import InterpSystem
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace System
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {S : System ι κ}

/-- An exact solution with an a posteriori error relative to the trial
vector. The norm estimates use the maximum across the two sides. -/
structure Solution (h : S.Bounds) where
  x : Twin ι
  w : Twin κ
  equations : S.Solves x w
  tail : ‖w‖ < 5/10^10
  fast : ‖x - splitSolve S.T S.rhs‖ < 3.77/10^6
  trial : ‖x - h.trial‖ < 3.77/10^6 + (16.16+3.89)*h.radius

namespace Bounds
variable (h : S.Bounds)

theorem exists_solution : Nonempty (Solution h) := by
  obtain ⟨w,hw,hb,hd,_⟩ := h.blocks.solve_all
  change ‖h.fast w - h.fast 0‖ < _ at hd
  refine ⟨h.fast w,w,(h.equations _ _).mpr ⟨rfl,hw.symm⟩,hb,?_,?_⟩
  · rwa [show h.fast 0 = splitSolve S.T S.rhs by rw [fast,h.at_zero]] at hd
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (h.fast 0) _).trans_lt
    refine add_lt_add_of_lt_of_le hd ?_
    rw [norm_sub_rev]
    exact h.trial_bound

def solution := h.exists_solution.some

include h in
theorem unique {x x' : Twin ι} {w w' : Twin κ}
    (he : S.Solves x w) (he' : S.Solves x' w') : x = x' ∧ w = w' := by
  obtain ⟨rfl,h₁⟩ := (h.equations x w).mp he
  obtain ⟨rfl,h₂⟩ := (h.equations x' w').mp he'
  have hw : w = w' := (h.blocks.contraction.fixedPoint_unique
    (x := w) h₁.symm).trans (h.blocks.contraction.fixedPoint_unique
    (x := w') h₂.symm).symm
  rw [hw]
  exact ⟨rfl,rfl⟩

theorem allocation (hr : (16.16+3.89)*h.radius ≤ 0.73/10^6) :
    ‖h.solution.x - h.trial‖ < 4.5/10^6 ∧ ‖h.solution.w‖ < 5.9/10^10 := by
  constructor
  · linarith only [h.solution.trial,hr]
  · linarith only [h.solution.tail]

end Bounds
end System

end Interpolation

end PlanarLJ.Spectral
