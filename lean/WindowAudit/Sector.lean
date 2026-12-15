import WindowAudit.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.LinearCombination

/-! Scalar inequalities for the sector-area correspondence in Section 6.
    The angular variable x is the relative rotation divided by π/3. -/

noncomputable section
open Real
namespace WindowAudit

def angleError : ℝ := π / 3 - Real.sqrt 3 / 2
def sectorSq : ℝ := 1 / 4 + angleError ^ 2
def sectorK : ℝ := Real.sqrt sectorSq / (2 * π)

def radialFactor (x : ℝ) := 1/2 - 3*x/8 - x^2/6
def sineFactor (x : ℝ) := 1 - (x + x^2)/2

theorem angleError_bounds : 0 < angleError ∧ angleError < 182/1000 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hl : (1732:ℝ)/1000 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hu : Real.sqrt 3 < (1733:ℝ)/1000 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  unfold angleError
  constructor <;> linarith [Real.pi_gt_d4,Real.pi_lt_d4]

theorem sectorSq_bounds : 1/4 ≤ sectorSq ∧ sectorSq ≤ 2/7 := by
  have h := pow_le_pow_left₀ angleError_bounds.1.le angleError_bounds.2.le 2
  unfold sectorSq
  constructor <;> linarith [sq_nonneg angleError]

theorem sectorK_bounds : 79/1000 < sectorK ∧ sectorK < 17/200 := by
  have h := pow_le_pow_left₀ angleError_bounds.1.le angleError_bounds.2.le 2
  have hs : 0 ≤ sectorSq := by unfold sectorSq; positivity
  have h1 : (1:ℝ)/2 ≤ Real.sqrt sectorSq := by
    rw [Real.le_sqrt (by norm_num) hs]
    linarith [sectorSq_bounds.1]
  have h2 : Real.sqrt sectorSq < (533:ℝ)/1000 := by
    rw [Real.sqrt_lt hs (by norm_num)]
    unfold sectorSq
    linarith
  unfold sectorK
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith [Real.pi_gt_d4,Real.pi_lt_d4]

theorem sineFactor_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    0 ≤ sineFactor x ∧ sineFactor x ≤ 1 := by
  unfold sineFactor
  constructor <;> nlinarith

theorem sine_sector_lower {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    π * x * sineFactor x ≤ Real.sin (π*x) := by
  have pi0 := Real.pi_pos
  by_cases hl : x ≤ 1/4
  · rcases eq_or_lt_of_le h0 with rfl|hp
    · simp
    have hπ : π ^ 2 < 10 := by nlinarith [Real.pi_lt_d4]
    have hr : π*x ≤ 1 := by nlinarith [Real.pi_lt_d4]
    have hh : 0 ≤ 2-(π^2-2)*x := by
      nlinarith [mul_le_mul_of_nonneg_right hπ.le h0]
    refine le_trans ?_ (Real.sin_gt_sub_cube (mul_pos pi0 hp) hr).le
    rw [← sub_nonneg]
    unfold sineFactor
    convert mul_nonneg (show 0 ≤ π*x^2/4 by positivity) hh using 1
    ring
  · let y := 1/2 - x
    have hy : 0 ≤ y := by unfold y; linarith
    have hy' : y ≤ 1/4 := by unfold y; linarith
    have hk : 0 ≤ (1:ℝ)/8 + (5/4-π/2)*y-y^2/2 := by
      nlinarith [Real.pi_lt_d4,mul_le_mul_of_nonneg_right Real.pi_lt_d4.le hy]
    have eq : Real.sin (π*x) = Real.cos (π*y) := by
      rw [← Real.sin_pi_div_two_sub]
      unfold y
      congr 1
      ring
    rw [eq]
    refine le_trans ?_ (Real.one_sub_sq_div_two_le_cos (x:=π*y))
    rw [← sub_nonneg]
    have he : 0 ≤ 1-5*π/16 := by linarith [Real.pi_lt_d4]
    convert add_nonneg he (mul_nonneg (mul_nonneg pi0.le hy) hk) using 1
    unfold sineFactor y
    ring

theorem radialFactor_lower {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    1-Real.sqrt (1-x+x^2) ≤ x * radialFactor x := by
  have h2 := pow_le_pow_left₀ h0 h1 2
  have h3 := pow_le_pow_left₀ h0 h1 3
  have hp : 0 ≤ (1:ℝ)/24 + 5*x/192 - x^2/8 - x^3/36 := by linarith
  have hs : 0 ≤ 1-x+x^2 := by nlinarith
  have hh : (1 - x * radialFactor x)^2 ≤ 1-x+x^2 := by
    rw [← sub_nonneg]
    convert mul_nonneg (pow_nonneg h0 3) hp using 1
    unfold radialFactor
    ring
  linarith [le_of_sq_le_sq (hh.trans_eq (Real.sq_sqrt hs).symm) (Real.sqrt_nonneg _)]

theorem polynomial_slack {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    0 ≤ (1:ℝ)/4 - (radialFactor x)^2 - 2/7*(1-(sineFactor x)^2) := by
  let y := 1/2-x
  have hy : 0 ≤ y := sub_nonneg.mpr h1
  have hy' : y ≤ 1/2 := by unfold y; linarith
  have h : 0 ≤ (1:ℝ)/12 - 11*y/252 := by linarith
  have p : 0 ≤ (41:ℝ)/8064 + 185*y/1344 + y^2*(1/12 - 11*y/252) :=
    add_nonneg (by positivity) (mul_nonneg (sq_nonneg _) h)
  convert mul_nonneg h0 p using 1
  unfold radialFactor sineFactor y
  ring

theorem sector_factors {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    (radialFactor x)^2 + angleError^2 ≤ sectorSq * (sineFactor x)^2 := by
  obtain ⟨hz,ho⟩ := sineFactor_bounds h0 h1
  have h := mul_le_mul_of_nonneg_right sectorSq_bounds.2
    (show 0 ≤ 1 - (sineFactor x)^2 by nlinarith)
  have p := polynomial_slack h0 h1
  unfold sectorSq at *
  nlinarith

theorem sector_scalar {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    (1 - Real.sqrt (1-x+x^2))^2 + (angleError*x)^2 ≤
      (sectorK * (2*Real.sin (π*x)))^2 := by
  have hs : 0 ≤ 1-Real.sqrt (1-x+x^2) := by
    rw [sub_nonneg,Real.sqrt_le_iff]
    exact ⟨by norm_num,by nlinarith⟩
  have hsq : 0 ≤ sectorSq := by unfold sectorSq; positivity
  have he : π*x*sineFactor x ≤ Real.sin (π*x) := sine_sector_lower h0 h1
  have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ sectorK * 2 by
    linarith [sectorK_bounds.1])
  have hid : sectorK * 2 * (π*x*sineFactor x) =
      Real.sqrt sectorSq * x * sineFactor x := by
    unfold sectorK
    field_simp
  rw [hid,mul_assoc sectorK 2] at hm
  calc
    _ ≤ (x*radialFactor x)^2 + (angleError*x)^2 :=
      add_le_add_right (pow_le_pow_left₀ hs (radialFactor_lower h0 h1) 2) _
    _ = x^2 * ((radialFactor x)^2 + angleError^2) := by ring
    _ ≤ x^2 * (sectorSq * (sineFactor x)^2) :=
      mul_le_mul_of_nonneg_left (sector_factors h0 h1) (sq_nonneg _)
    _ = (Real.sqrt sectorSq*x*sineFactor x)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hsq]; ring
    _ ≤ _ := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) h0) (sineFactor_bounds h0 h1).1) hm 2

end WindowAudit
