import CapSliceTurn
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

open Body Quant
variable {K : Set Pt} {M s t : ℝ}
local notation "k" => Real.sqrt 3

namespace Bound

theorem rows_cap (b : Bound K M) (h : Hex K) (t y : ℝ) : ‖rows K t y‖ ≤ M := by
  rw [rows,Real.norm_of_nonneg (width_nonneg _ _)]
  by_cases hy : |y| ≤ reach (moving K t)/2
  · have hh := (le_abs_self _).trans (b.coord _ _ ((h.moved t).right_mem hy).1).1
    change right (moving K t) y ≤ M at hh
    exact (le_add_of_nonneg_left (show 0 ≤ k * |y| by positivity)).trans hh
  have hh := (h.moved t).right_exterior (le_of_not_ge hy)
  unfold right at hh
  exact (le_trans (by linarith only [hh] : width (moving K t ∩ sector) y ≤ 0) b.pos.le)

theorem right_joint (b : Bound K M) (h : Hex K) :
    LipschitzWith (rate M + k).toNNReal (fun p : ℝ × ℝ => right (moving K p.1) p.2) := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨t,y⟩ ⟨s,u⟩
  have hp := b.rate_pos
  rw [Real.coe_toNNReal _ (by positivity),Prod.dist_eq,Real.dist_eq,Real.dist_eq,
    Real.dist_eq,add_mul]
  refine (abs_sub_le _ (right (moving K s) y) _).trans ?_
  exact add_le_add ((b.right_turn h y t s).trans (mul_le_mul_of_nonneg_left
      (le_max_left _ _) hp.le))
    (((h.moved s).right_lip y u).trans (mul_le_mul_of_nonneg_left
      (le_max_right _ _) (Real.sqrt_nonneg _)))

private theorem reach_side (b : Bound K M) (h : Hex K) (t s : ℝ) :
    k/2*(reach (moving K t)-reach (moving K s)) ≤ rate M * |t-s| := by
  rcases le_total (reach (moving K t)) (reach (moving K s)) with hr|hr
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hr)).trans
      (mul_nonneg b.rate_pos.le (abs_nonneg _))
  let y := reach (moving K s)/2
  have hy : |y| = y := abs_of_pos (half_pos (h.moved s).reach_pos)
  have hz : |y| ≤ reach (moving K t)/2 := hy.le.trans (div_le_div_of_nonneg_right hr (by norm_num))
  have hh := (h.moved s).right_exterior (y:=y) hy.ge
  rw [hy] at hh
  have h₁ := (le_abs_self _).trans (b.right_turn h y t s)
  rw [hh] at h₁
  have h₂ := (h.moved t).lower_right hz
  unfold y at h₁ h₂
  linarith only [h₁,h₂]

theorem reach_lip (b : Bound K M) (h : Hex K) :
    LipschitzWith (rate M / (k/2)).toNNReal (fun t => reach (moving K t)) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  have hp := b.rate_pos
  rw [Real.coe_toNNReal _ (by positivity),Real.dist_eq,Real.dist_eq,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity),mul_comm _ (k/2),← abs_of_nonneg (by positivity : 0 ≤ k/2),
    ← abs_mul,abs_le]
  have hh := b.reach_side h s t
  rw [abs_sub_comm s t] at hh
  exact ⟨by linarith only [hh],b.reach_side h t s⟩

end Bound

namespace Hex

theorem continuous_reach (h : Hex K) : Continuous (fun t => reach (moving K t)) := by
  obtain ⟨_,b⟩ := h.bound
  exact (b.reach_lip h).continuous

theorem continuous_right (h : Hex K) :
    Continuous (fun p : ℝ × ℝ => right (moving K p.1) p.2) := by
  obtain ⟨_,b⟩ := h.bound
  exact (b.right_joint h).continuous

theorem continuous_rows (h : Hex K) : Continuous (fun p : ℝ × ℝ => rows K p.1 p.2) := by
  have hh := h.continuous_right.sub
    (show Continuous (fun p : ℝ × ℝ => k*|p.2|) by fun_prop)
  simpa only [right,add_sub_cancel_left,rows] using hh

theorem continuous_cum (h : Hex K) (u : ℝ) : Continuous (fun t => cum (rows K t) u) := by
  obtain ⟨M,b⟩ := h.bound
  let H := (Set.Icc (-M) M).indicator (fun _ => M)
  have hi : Integrable H := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hh (t y : ℝ) : ‖rows K t y‖ ≤ H y := by
    unfold H
    by_cases hy : y ∈ Set.Icc (-M) M
    · rw [Set.indicator_of_mem hy]
      exact b.rows_cap h t y
    rw [Set.indicator_of_notMem hy,b.rows_zero h t y
      (lt_of_not_ge (mt abs_le.mp hy)).le,norm_zero]
  have hm (t : ℝ) : AEStronglyMeasurable (rows K t) (volume.restrict (Set.Iic u)) :=
    (h.rows_continuous t).aestronglyMeasurable
  have hc (y : ℝ) : Continuous (fun t => rows K t y) := by
    have hh : Continuous (fun t : ℝ => (t,y)) := by fun_prop
    simpa only [Function.comp_def] using h.continuous_rows.comp hh
  have hg : Integrable H (volume.restrict (Set.Iic u)) := hi.integrableOn
  unfold cum
  exact continuous_of_dominated (F := rows K) (μ := volume.restrict (Set.Iic u)) (bound := H)
    hm (fun t => Eventually.of_forall (hh t)) hg (Eventually.of_forall hc)

end Hex
end PlanarLJ.Cap.Slice
