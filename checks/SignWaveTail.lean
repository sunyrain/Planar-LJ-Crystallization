import SignWaveLine
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Wave

variable {f : ℝ → ℝ → ℂ} {C : ℝ}

def tailTrace (f : ℝ → ℝ → ℂ) (W : Basis) := ∑' i, row f W (i+2)

theorem tail_trace_bound (hf : Continuous (f 0.34)) (hc : 0 ≤ C)
    (h : ∀ t, |t| ≤ 5/6 → ‖f 0.34 t‖ ≤ C) {u : ℝ} (hu : 0 < u)
    (b : Bool) (x : Seq₁ Slot) (w : Seq₁ Tail) :
    |tailTrace f (family u b x w) / u| ≤ ‖w‖ * 123 * C := by
  let a (i : ℕ) := |w (i,true)| + |w (i,false)|
  have ha : HasSum a ‖w‖ := by
    apply (sum_abs w).prod_fiberwise
    intro i
    simpa only [Fintype.sum_bool] using
      hasSum_fintype (fun d : Bool => |w (i,d)|)
  let r (i : ℕ) := row f (family u b x w) (i+2)
  have he (i : ℕ) : ‖r i‖ ≤ a i * (u * (123*C)) := by
    have hh (d : Bool) :
        |u * masked w i d * column f (late i) d| ≤ |w (i,d)| * (u * (123*C)) := by
      rw [abs_mul,abs_mul,abs_of_pos hu]
      by_cases hi : Active i
      · rw [masked,if_pos hi,mul_assoc,mul_left_comm u]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (column_bound hf hc h _ _) hu.le) (abs_nonneg _)
      rw [masked,if_neg hi,abs_zero,mul_zero,zero_mul]
      positivity
    dsimp only [r,a]
    rw [row_line hf,Real.norm_eq_abs,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hh true) (hh false))
  have hp := ha.mul_right (u*(123*C))
  have hs := hp.summable.of_nonneg_of_le (fun _ => norm_nonneg _) he
  rw [abs_div,abs_of_pos hu,div_le_iff₀ hu,← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hasSum_le he hs.hasSum hp).trans
  exact le_of_eq (by ring)

/-- A point column is an atom even after any number of differentiations. -/
theorem piece_point (f : ℝ → ℝ → ℂ) (k t : ℝ) (a : ℂ) (hk : 0.34 ≤ k ∧ k ≤ 0.54)
    (ht : |t| ≤ 5/6) :
    piece f (Segment.point k t a hk ht) = a * f k t := by
  rw [piece,smallMeasure,← intervalIntegral.integral_of_le zero_le_one]
  simp [Segment.point,Segment.amp,Segment.y,show phase t 0 = 1 by simp [phase]]

def pointTrace (f : ℝ → ℝ → ℂ) (fast : Bool) (v : ℤ → ℂ) :=
  ∑ i : Mode, (v i * f (pointRate fast) (gridFreq i)).re

theorem point_rows (f : ℝ → ℝ → ℂ) (u : ℝ) (b : Bool) (x : Seq₁ Slot) (w : Seq₁ Tail) :
    row f (family u b x w) 0 + row f (family u b x w) 1 =
      u * (pointTrace f true (modeMix x) + pointTrace f false (fun i => ↑(slow b)*coeff i)) := by
  rw [row,row,tsum_fintype,tsum_fintype]
  have he (i : Mode) := family_modes u b x w i.2
  simp only [Coefficients.pieces,piece_point,he,Complex.re_sum,pointTrace,mul_add,
    Finset.mul_sum]
  congr 1
  all_goals
    apply Finset.sum_congr rfl
    intro i _
    simp only [pointRate,Bool.false_eq_true,if_true,if_false,Basis.data,family,
      Complex.ofReal_mul,mul_assoc,Complex.re_ofReal_mul]

end Wave

end Interpolation

end PlanarLJ.Spectral
