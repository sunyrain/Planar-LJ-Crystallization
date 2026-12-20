import CapTravelAngle
import Mathlib.Analysis.Real.Pi.Bounds
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Travel
open Slice Body Real
variable {M x y u v s r t a b C d : ℝ} {K : Set Pt} {f g : ℝ → ℝ}

theorem turn : 106/125 ≤ sin (81/80) := by
  let d := π/3-81/80
  have hd : 0 ≤ d := by unfold d; linarith only [pi_gt_d2]
  have hu : d ≤ 87/2500 := by unfold d; linarith only [pi_lt_d4]
  have hc : 99939/100000 ≤ cos d := by
    linarith only [one_sub_sq_div_two_le_cos (x := d),pow_le_pow_left₀ hd hu 2]
  have hs : 433/250 ≤ √3 := by
    nlinarith only [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),sqrt_nonneg 3]
  rw [show (81/80:ℝ) = π/3-d by unfold d; ring,sin_sub,sin_pi_div_three,cos_pi_div_three]
  linarith only [mul_le_mul hs hc (by norm_num) (sqrt_nonneg _),sin_le hd,hu]

theorem sine (hx : 0 ≤ x) (hu : x ≤ 81/80) : (106/125)*(80/81*x) ≤ sin x := by
  let t := 80/81*x
  have ht : 0 ≤ t := by unfold t; positivity
  have he := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,pi_pos.le⟩
    (show (81/80:ℝ) ∈ Set.Icc 0 π from ⟨by norm_num,by linarith only [pi_gt_d2]⟩)
    (show 0 ≤ 1-t by unfold t; linarith only [hu]) ht (sub_add_cancel 1 t)
  simp only [smul_eq_mul,mul_zero,sin_zero,zero_add] at he
  rw [show t*(81/80) = x by unfold t; ring] at he
  exact (mul_le_mul_of_nonneg_right turn ht).trans (by rwa [mul_comm])

theorem price (hp : 0 < M) (h : 3*|v-u| ≤ π/2) (h₁ : x ≤ 16/27*M*|v-u|) (h₂ : x ≤ M/5) :
    x ≤ 25/212*M * √(norm2 (spinAt (6*v) - spinAt (6*u))) := by
  let t := 3*|v-u|
  have ht : 0 ≤ t := by unfold t; positivity
  have hh : t ≤ π/2 := h
  have he : √(norm2 (spinAt (6*v) - spinAt (6*u))) = 2*sin t := by
    have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht (by linarith only [hh,pi_pos])
    rw [chord_sq,sqrt_sq_eq_abs]
    rcases le_total u v with hl|hl
    · have ha : t = 3*(v-u) := by unfold t; rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      rw [← ha,abs_of_nonneg (by positivity)]
    have ha : 3*(v-u) = -t := by unfold t; rw [abs_of_nonpos (sub_nonpos.mpr hl)]; ring
    rw [ha,sin_neg,mul_neg,abs_neg,abs_of_nonneg (by positivity)]
  rw [he]
  rcases le_total t (81/80) with hl|hl
  · have h₃ := mul_le_mul_of_nonneg_left (sine ht hl) hp.le
    unfold t at *
    linarith only [h₁,h₃]
  have hy : 106/125 ≤ sin t := turn.trans
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_pos]) hh hl)
  linarith only [h₂,mul_le_mul_of_nonneg_left hy hp.le]

theorem margin (hp : M < 22/15) : 25/212*M < 9/52 := by linarith only [hp]

end Travel

end PlanarLJ.Cap
