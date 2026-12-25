-- SPDX-License-Identifier: CC-BY-4.0
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Scalar implications for Sections 12–14 of Sharp orientation costs, v2.
   Geometry supplies the speed and angular bounds, the boundary matching
   theorem, the cut and variation estimates, and the atomistic inequalities. -/
noncomputable section
namespace ShortSelection
open Real

theorem area_ratio : 2*√3/π < (9:ℝ)/8 := by
  have h : √3 < (7:ℝ)/4 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  exact (div_lt_iff₀ pi_pos).mpr (by linarith [pi_gt_d2])

/-- Use x = m² and y = q/m². -/
theorem speed_sq {x y : ℝ} (hx : 3/4 ≤ x) (hy : 1 ≤ y) (hy' : y ≤ 9/8) :
    1 - 2*x*y + x*y^2 ≤ 67/256 := by
  have h : (y-1)^2 ≤ 1/64 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ x by linarith)]

/-- The rise and return are taken within one period. -/
theorem oscillation {rise elapsed : ℝ} (hu : 4*rise ≤ elapsed)
    (hd : 8*rise ≤ π/3-elapsed) : rise ≤ π/36 := by linarith

private theorem at_switch :
    √67/16*(π/10) ≤ 161/1000 ∧
    √((1-√3/2)^2+(π/36)^2) ≤ 161/1000 ∧
    161/1000 ≤ sin (3*(π/10))/5 := by
  have hp : π < 22/7 := by linarith [pi_lt_d20]
  have hu : √67 ≤ (819:ℝ)/100 := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 67 by norm_num)]
  have hb : (1732:ℝ)/1000 ≤ √3 := by
    nlinarith [sqrt_nonneg 3, sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hc : (222:ℝ)/100 ≤ √5 := by
    nlinarith [sqrt_nonneg 5, sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hu pi_pos.le]
  · apply (sqrt_le_iff).2
    refine ⟨by norm_num, ?_⟩
    have hπ : π^2 ≤ (22/7:ℝ)^2 := by nlinarith [pi_pos]
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  · rw [show 3*(π/10) = π/2-π/5 by ring, sin_pi_div_two_sub, cos_pi_div_five]
    linarith

/-- The continuous range of angles, including zero and the antipodal label. -/
theorem all_angles {β d : ℝ} (h₀ : 0 ≤ β) (h₁ : β ≤ π/6)
    (hs : d ≤ √67/16*β) (hd : d ≤ √((1-√3/2)^2+(π/36)^2)) :
    d ≤ (1/10)*(2*sin (3*β)) := by
  obtain ⟨ha, hb, hc⟩ := at_switch
  by_cases h : β ≤ π/10
  · let t := β/(π/10)
    have hp : 0 < π/10 := by positivity
    have ht : 0 ≤ t := div_nonneg h₀ hp.le
    have hu : t ≤ 1 := (div_le_one hp).mpr h
    have he : t*(π/10) = β := div_mul_cancel₀ _ hp.ne'
    have hsin := strictConcaveOn_sin_Icc.concaveOn.2
      (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
      (show 3*(π/10) ∈ Set.Icc 0 π from ⟨by linarith, by linarith⟩)
      (sub_nonneg.mpr hu) ht (show 1-t+t = 1 by ring)
    simp only [smul_eq_mul, sin_zero, mul_zero, zero_add] at hsin
    rw [show t*(3*(π/10)) = 3*β by linarith] at hsin
    have hh := mul_le_mul_of_nonneg_left (ha.trans hc) ht
    rw [show t*(√67/16*(π/10)) = √67/16*β by
      rw [← he]; ring] at hh
    linarith
  · have hsin := sin_le_sin_of_le_of_le_pi_div_two
      (show -(π/2) ≤ 3*(π/10) by linarith [pi_pos])
      (show 3*β ≤ π/2 by linarith) (by linarith)
    linarith

/-- Polar distance, with the smaller radius named x. The clock bounds
    include both the rise and the return within one sixth of a turn. -/
theorem polar_pair {β d x y δ elapsed : ℝ} (h₀ : 0 ≤ β) (h₁ : β ≤ π/6)
    (hs : d ≤ √67/16*β) (hx : √3/2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hu : 4*|δ| ≤ elapsed) (hr : 8*|δ| ≤ π/3-elapsed)
    (hp : d^2 = (y-x)^2 + 2*x*y*(1-cos δ)) :
    d ≤ (1/10)*(2*sin (3*β)) := by
  apply all_angles h₀ h₁ hs
  have ha := oscillation hu hr
  have hx₀ : 0 ≤ x := le_trans (by positivity) hx
  have hy₀ := hx₀.trans hxy
  have hprod : x*y ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right (hxy.trans hy) hy₀]
  have hcos := mul_le_mul_of_nonneg_right hprod (sub_nonneg.mpr (cos_le_one δ))
  have hrad : (y-x)^2 ≤ (1-√3/2)^2 := by
    nlinarith [sq_nonneg (y-x), mul_nonneg (sub_nonneg.mpr hxy)
      (show 0 ≤ (1-√3/2)-(y-x) by linarith)]
  have hang : δ^2 ≤ (π/36)^2 := by
    rw [← sq_abs δ]
    nlinarith [abs_nonneg δ, mul_le_mul_of_nonneg_left ha (abs_nonneg δ),
      mul_le_mul_of_nonneg_right ha (show 0 ≤ π/36 by positivity)]
  apply le_sqrt_of_sq_le
  nlinarith [one_sub_sq_div_two_le_cos (x := δ)]

theorem selection_gap {M T P S E : ℝ} (hM : M ≤ 22/15) (hT : 0 ≤ T)
    (hatoms : P + T/6 ≤ E) (hgeom : S ≤ P + M*T/10) :
    T/50 ≤ E-S := by
  linarith [mul_le_mul_of_nonneg_right hM hT]

theorem vanishing {M T P S E : ℝ} (hM : M ≤ 22/15) (hT : 0 ≤ T)
    (hatoms : P + T/6 ≤ E) (hgeom : S ≤ P + M*T/10) (hrec : E ≤ S) :
    T = 0 ∧ E = S ∧ P = S := by
  have h := selection_gap hM hT hatoms hgeom
  have ht : T = 0 := by linarith
  rw [ht, mul_zero] at hgeom
  exact ⟨ht, by linarith, by linarith⟩

/-- At the auxiliary minimum use B = √A times the paper's B divided by L. -/
theorem bulk_absorption {D I B : ℝ} (hd : 0 ≤ D)
    (hcut : B ≤ D+2*I) (hvar : I ≤ D+(3*D+5*I)/8) :
    I ≤ 11*D/3 ∧ B/16 ≤ 9*D/16 := by
  constructor <;> linarith

theorem curvature {l r x : ℝ} (hl : 1 ≤ l) (hr : 0 ≤ r) (hx : -1 ≤ x) :
    (1+l*r)*(1-l^2*r) ≤ 1-l^3*r^2 + l*(l-1)*r*x := by
  have h : 0 ≤ l*(l-1)*r := by
    have ht : 0 ≤ l-1 := by linarith
    positivity
  linarith [mul_le_mul_of_nonneg_left hx h]

end ShortSelection

#print axioms ShortSelection.area_ratio
#print axioms ShortSelection.speed_sq
#print axioms ShortSelection.polar_pair
#print axioms ShortSelection.vanishing
#print axioms ShortSelection.bulk_absorption
#print axioms ShortSelection.curvature
