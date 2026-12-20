import CapSliceEnds
import CapSliceLeft
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

open Body
variable {K : Set Pt} {x y : ℝ}

namespace Hex

theorem extreme_point (h : Hex K) (hy : y = low (K ∩ sector) ∨ y = high (K ∩ sector)) :
    (Real.sqrt 3 * |y|,y) ∈ K ∩ sector := by
  have hh := (height_pos h.sector_compact h.sector_positive).le
  have hm : y ∈ Set.Icc (low (K ∩ sector)) (high (K ∩ sector)) := by
    rcases hy with h'|h'
    · rw [h']; exact Set.left_mem_Icc.mpr hh
    rw [h']; exact Set.right_mem_Icc.mpr hh
  obtain ⟨x,hx⟩ := fiber_nonempty h.sector_compact h.sector_convexity
    (nonempty h.sector_positive) hm
  rw [← h.extreme hx hy]
  exact hx

/-- The two rays at angles `±π/6` are related by one lattice turn.
No reflection symmetry of the body is assumed. -/
theorem balance (h : Hex K) : low (K ∩ sector) = -high (K ∩ sector) := by
  have hl := h.wall_flip (h.extreme_point (Or.inl rfl)).1
  have hh := h.wall_flip (h.extreme_point (Or.inr rfl)).1
  have h₁ := (height_range h.sector_compact hh).1
  have h₂ := (height_range h.sector_compact hl).2
  linarith only [h₁,h₂]

theorem high_pos (h : Hex K) : 0 < high (K ∩ sector) := by
  linarith only [h.balance,height_pos h.sector_compact h.sector_positive]

theorem reach_pos (h : Hex K) : 0 < reach K := mul_pos (by norm_num) h.high_pos

theorem sector_target (h : Hex K) :
    Quant.Target (width (K ∩ sector)) (-(reach K/2)) (reach K/2) := by
  have he : reach K/2 = high (K ∩ sector) := by unfold reach; ring
  rw [he,← h.balance]
  exact target h.sector_compact h.sector_convexity h.sector_positive

theorem level_eq (h : Hex K) :
    Set.Icc (low (K ∩ sector)) (high (K ∩ sector)) =
      Set.Icc (-(reach K/2)) (reach K/2) := by rw [h.balance,reach]; ring_nf

theorem base_mem (h : Hex K) (hy : |y| ≤ reach K/2) :
    (Real.sqrt 3*|y|,y) ∈ K ∩ sector := by
  have he : ∀ t ∈ Set.Icc 0 (high (K ∩ sector)), (Real.sqrt 3*|t|,t) ∈ K := by
    intro t ht
    let m := high (K ∩ sector)
    have hm : 0 < m := h.high_pos
    have hx : (Real.sqrt 3*|m|,m) ∈ K := (h.extreme_point (Or.inr rfl)).1
    have hh := h.convex h.origin_mem hx
      (sub_nonneg.mpr ((div_le_one hm).mpr ht.2))
      (div_nonneg ht.1 hm.le) (sub_add_cancel 1 (t/m))
    rw [show ((1-t/m) • (0:Pt) + (t/m) • (Real.sqrt 3*|m|,m)) =
        (Real.sqrt 3*|t|,t) by
      ext <;> simp [abs_of_pos hm,abs_of_nonneg ht.1] <;> field_simp] at hh
    exact hh
  rw [show reach K/2 = high (K ∩ sector) by unfold reach; ring] at hy
  rcases le_total 0 y with h₀|h₀
  · exact ⟨he y ⟨h₀,(le_abs_self _).trans hy⟩,le_refl (Real.sqrt 3 * |y|)⟩
  simpa only [neg_neg] using h.wall_flip
    (he (-y) ⟨neg_nonneg.mpr h₀,(neg_le_abs _).trans hy⟩)

end Hex
end PlanarLJ.Cap.Slice
