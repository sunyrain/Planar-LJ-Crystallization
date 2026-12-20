import CapSliceJoint
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

open Body Quant
variable {K : Set Pt}

namespace Hex

/-- The dependence of the matching height is continuous also at
fractions zero and one, where the row lengths vanish. -/
theorem joint_Y (h : Hex K) : Continuous (fun p : ℝ × ℝ => Y K p.1 p.2) := by
  let a := volume.real K/6
  let value := fun p : ℝ × ℝ => max 0 (min (p.1*a) a)
  let top := fun p : ℝ × ℝ => reach (moving K p.2)/2
  have hv : Continuous value := by unfold value; fun_prop
  have htop : Continuous top := (h.continuous_reach.comp continuous_snd).div_const _
  have he (p : ℝ × ℝ) : cum (rows K p.2) (Y K p.1 p.2) = value p := by
    have hh := ((h.rows_target p.2).chosen (p.1 * ∫ u, rows K p.2 u)).2
    unfold Y
    rw [hh,h.rows_mass]
  have hb (p : ℝ × ℝ) : Y K p.1 p.2 ∈ Set.Icc (-(top p)) (top p) :=
    abs_le.mp (h.Y_bound _ _)
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_order.mpr
  constructor
  · intro u hu
    by_cases ha : u < -top p
    · filter_upwards [(htop.neg.tendsto p).eventually_const_lt ha] with q hq
      exact hq.trans_le (hb q).1
    have hU : u ∈ Set.Icc (-(top p)) (top p) := ⟨le_of_not_gt ha,hu.le.trans (hb p).2⟩
    have hm := ((h.rows_target p.2).strict hU (hb p) hu).trans_eq (he p)
    have ht : Continuous (fun q : ℝ × ℝ => cum (rows K q.2) u) :=
      (h.continuous_cum u).comp continuous_snd
    filter_upwards [(ht.tendsto p).eventually_lt (hv.tendsto p) hm] with q hq
    exact lt_of_not_ge fun hl => (hq.trans_eq (he q).symm).not_ge
      ((h.rows_target q.2).toDensity.mono hl)
  intro u hu
  by_cases ha : top p < u
  · filter_upwards [(htop.tendsto p).eventually_lt_const ha] with q hq
    exact (hb q).2.trans_lt hq
  have hU : u ∈ Set.Icc (-(top p)) (top p) := ⟨(hb p).1.trans hu.le,le_of_not_gt ha⟩
  have hm := (he p).symm.trans_lt ((h.rows_target p.2).strict (hb p) hU hu)
  have ht : Continuous (fun q : ℝ × ℝ => cum (rows K q.2) u) :=
    (h.continuous_cum u).comp continuous_snd
  filter_upwards [(hv.tendsto p).eventually_lt (ht.tendsto p) hm] with q hq
  exact lt_of_not_ge fun hl => ((he q).trans_lt hq).not_ge
    ((h.rows_target q.2).toDensity.mono hl)

theorem joint_X (h : Hex K) : Continuous (fun p : ℝ × ℝ => X K p.1 p.2) := by
  simpa only [Function.comp_def,X] using h.continuous_right.comp (continuous_snd.prodMk h.joint_Y)

theorem continuous_Y (h : Hex K) (s : ℝ) : Continuous (Y K s) := by
  simpa only [Function.comp_def] using h.joint_Y.comp
    (show Continuous (fun t : ℝ => (s,t)) by fun_prop)

theorem continuous_X (h : Hex K) (s : ℝ) : Continuous (X K s) := by
  simpa only [Function.comp_def] using h.joint_X.comp
    (show Continuous (fun t : ℝ => (s,t)) by fun_prop)

end Hex
end PlanarLJ.Cap.Slice
