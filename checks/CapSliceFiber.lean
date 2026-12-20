import CapSliceWall
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

open Body
variable {K : Set Pt} {x y : ℝ}

theorem base_le (K : Set Pt) (y : ℝ) : Real.sqrt 3 * |y| ≤ right K y :=
  le_add_of_nonneg_right (width_nonneg _ _)

theorem right_measurable (hm : MeasurableSet K) : Measurable (right K) :=
  (measurable_const.mul continuous_abs.measurable).add
    (width_measurable (hm.inter sector_closed.measurableSet))

namespace Hex

theorem left_eq (h : Hex K) (hy : |y| ≤ reach K / 2) :
    left (K ∩ sector) y = Real.sqrt 3 * |y| := by
  have hb := h.base_mem hy
  have hf := fiber_compact h.sector_compact y
  exact le_antisymm (csInf_le hf.bddBelow hb) (le_csInf ⟨_,hb⟩ (fun _ hx => hx.2))

theorem fiber_eq (h : Hex K) (hy : |y| ≤ reach K / 2) :
    fiber (K ∩ sector) y = Set.Icc (Real.sqrt 3 * |y|) (right K y) := by
  have hn : (fiber (K ∩ sector) y).Nonempty := ⟨_,h.base_mem hy⟩
  have hl : sInf (fiber (K ∩ sector) y) = Real.sqrt 3 * |y| := h.left_eq hy
  have hr : right K y = sSup (fiber (K ∩ sector) y) := by
    rw [right,width_eq h.sector_compact h.sector_convexity hn,hl]
    ring
  rw [fiber_segment h.sector_compact h.sector_convexity hn,hl,hr]

theorem height_bound (h : Hex K) (hx : (x,y) ∈ K ∩ sector) : |y| ≤ reach K/2 := by
  have hh := height_range h.sector_compact hx
  rw [h.level_eq] at hh
  exact abs_le.mpr hh

/-- The entire slice description, including both tips and boundary rays. -/
theorem mem_iff (h : Hex K) :
    (x,y) ∈ K ∩ sector ↔ |y| ≤ reach K/2 ∧ Real.sqrt 3*|y| ≤ x ∧ x ≤ right K y := by
  constructor
  · intro hx
    have hy := h.height_bound hx
    exact ⟨hy,by rw [← Set.mem_Icc,← h.fiber_eq hy]; exact hx⟩
  rintro ⟨hy,hx⟩
  change x ∈ fiber (K ∩ sector) y
  rw [h.fiber_eq hy]
  exact hx

theorem right_mem (h : Hex K) (hy : |y| ≤ reach K/2) :
    (right K y,y) ∈ K ∩ sector := h.mem_iff.mpr ⟨hy,base_le _ _,le_rfl⟩

theorem le_right (h : Hex K) (hx : (x,y) ∈ K) : x ≤ right K y := by
  rcases le_total x (Real.sqrt 3*|y|) with h'|h'
  · exact h'.trans (base_le _ _)
  exact (h.mem_iff.mp ⟨hx,h'⟩).2.2

theorem right_exterior (h : Hex K) (hy : reach K/2 ≤ |y|) :
    right K y = Real.sqrt 3*|y| := by
  rcases hy.eq_or_lt with he|he
  · apply h.extreme (h.right_mem he.symm.le)
    rw [h.balance]
    rw [reach,mul_div_cancel_left₀ _ (by norm_num)] at he
    rcases le_total y 0 with hh|hh
    · left; rw [abs_of_nonpos hh] at he; linarith
    right; rwa [abs_of_nonneg hh,eq_comm] at he
  have hn : y ∉ Set.Icc (low (K ∩ sector)) (high (K ∩ sector)) := by
    rw [h.level_eq]
    exact fun h' => he.not_ge (abs_le.mpr h')
  rw [right,width_outside h.sector_compact hn,add_zero]

theorem width_support (h : Hex K) :
    0 < width (K ∩ sector) y ↔ |y| < reach K/2 := by
  constructor
  · intro hp
    by_contra! hh
    have he := h.right_exterior hh
    unfold right at he
    linarith only [hp,he]
  intro hy
  exact h.sector_target.positive y (abs_lt.mp hy)

theorem tip_norm (h : Hex K) (hy : |y| = reach K/2) :
    Real.sqrt (norm2 (right K y,y)) = reach K := by
  rw [h.right_exterior hy.ge]
  apply (Real.sqrt_eq_iff_eq_sq (Rim.norm_pos _) h.reach_pos.le).mpr
  have he : reach K = 2*|y| := by linarith only [hy]
  rw [he,mul_pow,sq_abs]
  simp only [norm2,dot,← sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sq_abs]
  ring

end Hex
end PlanarLJ.Cap.Slice
