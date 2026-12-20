import CapSliceEdge
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

open Body
open scoped NNReal
variable {K : Set Pt} {M t u : ℝ}

def clip (K : Set Pt) (u : ℝ) := max (-(reach K/2)) (min (reach K/2) u)

/-- The angular flux is extended by zero beyond the two tips. -/
def angularFlux (K : Set Pt) (u : ℝ) :=
  reach K ^ 2 / 2 - right K (clip K u) ^ 2 / 2 - clip K u ^ 2 / 2

private theorem half_sq_lip {C : ℝ≥0} {f : ℝ → ℝ} (hl : LipschitzWith C f)
    (hm : 0 < M) (hb : ∀ u, |f u| ≤ M) :
    LipschitzWith (M.toNNReal * C) (fun u => (f u)^2/2) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hv : |f x + f y| ≤ 2*M :=
    (abs_add_le _ _).trans ((add_le_add (hb x) (hb y)).trans_eq (two_mul M).symm)
  rw [Real.dist_eq,← sub_div,sq_sub_sq,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    NNReal.coe_mul,Real.coe_toNNReal _ hm.le]
  have hw := hl.dist_le_mul x y
  rw [Real.dist_eq] at hw
  linarith only [mul_le_mul hv hw (abs_nonneg _) (by positivity)]

theorem clip_lip (K : Set Pt) : LipschitzWith 1 (clip K) :=
  (LipschitzWith.id.const_min _).const_max _

theorem clip_inside (hu : |u| ≤ reach K/2) : clip K u = u := by
  rw [clip,min_eq_right (abs_le.mp hu).2,max_eq_right (abs_le.mp hu).1]

theorem flux_inside (hu : |u| ≤ reach K/2) :
    angularFlux K u = ((reach K)^2-(right K u)^2-u^2)/2 := by
  rw [angularFlux,clip_inside hu]
  ring

namespace Hex

theorem clip_bound (h : Hex K) (u : ℝ) : |clip K u| ≤ reach K/2 := by
  have hp := h.reach_pos
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith only [hp]) (min_le_left _ _)⟩

theorem flux_zero (h : Hex K) (hu : reach K/2 ≤ |u|) : angularFlux K u = 0 := by
  have hp := half_pos h.reach_pos
  have ht : |clip K u| = reach K/2 := by
    rcases le_total 0 u with hh|hh
    · rw [abs_of_nonneg hh] at hu
      rw [clip,min_eq_left hu,max_eq_right (by linarith only [hp]),abs_of_pos hp]
    rw [abs_of_nonpos hh] at hu
    rw [clip,min_eq_right (hh.trans hp.le),max_eq_left (by linarith only [hu]),abs_neg,abs_of_pos hp]
  have hs := congrArg (fun x => x^2) (h.tip_norm ht)
  simp only [Real.sq_sqrt (Rim.norm_pos _)] at hs
  simp only [norm2,dot] at hs
  unfold angularFlux
  linarith only [hs]

theorem flux_lip (h : Hex K) : ∃ C : ℝ≥0, LipschitzWith C (angularFlux K) := by
  obtain ⟨M,b⟩ := h.bound
  have h₁ (x : ℝ) : |right K (clip K x)| ≤ M ∧ |clip K x| ≤ M := by
    have hm := (h.right_mem (h.clip_bound x)).1
    have hm : (right K (clip K x),clip K x) ∈ moving K 0 := by rw [moving_zero]; exact hm
    exact b.coord 0 _ hm
  have hf := half_sq_lip (h.right_lipschitz.comp (clip_lip K)) b.pos (fun x => (h₁ x).1)
  have hg := half_sq_lip (clip_lip K) b.pos (fun x => (h₁ x).2)
  exact ⟨_,((LipschitzWith.const (reach K ^ 2/2)).sub hf).sub hg⟩

theorem flux_deriv (hu : |u| < reach K/2)
    (hd : DifferentiableAt ℝ (right K) u) :
    deriv (angularFlux K) u = -u - right K u * deriv (right K) u := by
  have hh : HasDerivAt (fun y : ℝ => ((reach K)^2-(right K y)^2-y^2)/2)
      (-u - right K u * deriv (right K) u) u := by
    convert (((hd.hasDerivAt.pow 2).const_sub (reach K ^ 2)).sub
      ((hasDerivAt_id' u).pow 2)).div_const 2 using 1
    ring
  apply HasDerivAt.deriv
  apply hh.congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually_lt_const hu] with w hw
  exact flux_inside hw.le

end Hex
end PlanarLJ.Cap.Slice
