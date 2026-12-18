import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Scalar estimates in Two-Orientations.tex. These lemmas do not assume or
   prove any assertion about regularity of sections or convergence of BV fields. -/
noncomputable section
namespace TwoOrientations
open Real

def saving (β : ℝ) := cos (π/6-β) - cos (π/6)

/-- The exact difference from the charge J/12 factors into a square. -/
theorem gap_identity (β : ℝ) :
    sin (3*β)/6 - saving β =
      (2/3)*(cos (π/6-β) - cos (π/6))^2 * (cos (π/6-β) + 2*cos (π/6)) := by
  unfold saving
  rw [← cos_pi_div_two_sub, show π/2-3*β = 3*(π/6-β) by ring, cos_three_mul]
  linear_combination (2*cos (π/6-β) - 4/3*cos (π/6)) * sq_cos_pi_div_six

theorem upper_charge {β : ℝ} (h₀ : 0 ≤ β) (h₁ : β ≤ π/6) :
    saving β ≤ 2*sin (3*β)/12 := by
  have h : 0 ≤ cos (π/6-β) := cos_nonneg_of_mem_Icc
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hb : 0 ≤ cos (π/6) := by rw [cos_pi_div_six]; positivity
  have hgap : 0 ≤ sin (3*β)/6 - saving β := by rw [gap_identity]; positivity
  linarith

/-- The drop bound also covers the long-section Lipschitz bound. -/
theorem lower_charge {β : ℝ} (h₀ : 0 ≤ β) (h₁ : β ≤ π/6) :
    β/4 ≤ saving β := by
  have hb : π/24 ≤ 1-cos (π/6) := by
    have hcos : cos (π/6) ≤ 867/1000 := by nlinarith [sq_cos_pi_div_six]
    linarith [pi_lt_d2]
  let t := β/(π/6)
  have hp : 0 < π/6 := by positivity
  have ht : 0 ≤ t := div_nonneg h₀ hp.le
  have hu : t ≤ 1 := (div_le_one hp).mpr h₁
  have hmul : t*(π/6) = β := div_mul_cancel₀ _ hp.ne'
  have h := strictConcaveOn_cos_Icc.concaveOn.2
    (show (0:ℝ) ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith, by linarith⟩)
    (show π/6 ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith, by linarith⟩)
    ht (sub_nonneg.mpr hu) (show t+(1-t) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, cos_zero, mul_one] at h
  rw [show (1-t)*(π/6) = π/6-β by linarith] at h
  unfold saving
  linarith [mul_le_mul_of_nonneg_left hb ht]

/-- Inner and outer section radii r and R at heights below the incircle. -/
theorem long_inside {R r l x : ℝ} (hr : 0 ≤ r) (h : R^2-r^2 = 1/4)
    (ha : x ≤ l-r) (hb : x ≤ R-l) : x ≤ 1/4 := by
  by_contra! hn
  have hg : 1/2 < R-r := by linarith
  nlinarith [mul_pos (sub_pos.mpr hg) (show 0 < R+r+1/2 by linarith)]

theorem long_above {l x : ℝ} (hl : 1/4 ≤ l) (hx : x+l ≤ 1/2) :
    x ≤ 1/4 := by linarith

/-- The point has coordinates (v,w) in a frame pointing along the rotated
    normal and back towards the old one. K bounds the projections on *both*
    neighbouring normals, which are sixty degrees apart. -/
theorem sector_bound {v w K c s b : ℝ}
    (hb : b^2 = 3/4) (hb' : 1/2 ≤ b) (hc : c ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (hn : v^2+w^2 ≤ 1) (hv : v ≤ K) (hw : v/2+b*w ≤ K)
    (hd : 0 ≤ b*c+s/2-b) :
    c*v+s*w-K ≤ b*c+s/2-b := by
  let D := b*c+s/2-b
  have hD : 0 ≤ D := hd
  have hu : b*v+w/2 ≤ 1 := by nlinarith [sq_nonneg (v-b), sq_nonneg (w-1/2)]
  have hb₀ : 0 < b := by linarith
  have h₁ : 0 ≤ b-s+D/2 := by linarith
  have h₂ : 0 ≤ s-D/2 := by
    unfold D
    nlinarith [mul_le_mul_of_nonneg_left hc hb₀.le]
  have id : b*(c*v+s*w-K) = b*D*(b*v+w/2) +
      (b-s+D/2)*(v-K) + (s-D/2)*(v/2+b*w-K) := by
    unfold D
    linear_combination -(b*c+s/2-b)*v*hb
  apply le_of_mul_le_mul_left _ hb₀
  change b*(c*v+s*w-K) ≤ b*D
  rw [id]
  linarith [mul_le_mul_of_nonneg_left hu (mul_nonneg hb₀.le hD),
    mul_nonpos_of_nonneg_of_nonpos h₁ (sub_nonpos.mpr hv),
    mul_nonpos_of_nonneg_of_nonpos h₂ (sub_nonpos.mpr hw)]

theorem short_section {β v w K : ℝ} (h₀ : 0 ≤ β) (h₁ : β ≤ π/6)
    (hn : v^2+w^2 ≤ 1) (hv : v ≤ K) (hw : v/2+cos (π/6)*w ≤ K) :
    cos β*v+sin β*w-K ≤ saving β := by
  have hb : 1/2 ≤ cos (π/6) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos])
      (by linarith [pi_pos]) (by linarith [pi_pos])
  have hs : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith [pi_pos])
  have hs' : sin β ≤ 1/2 := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith [pi_pos]) h₁
  have hd : 0 ≤ saving β := le_trans (by linarith : 0 ≤ β/4) (lower_charge h₀ h₁)
  have he : saving β = cos (π/6)*cos β + sin β/2 - cos (π/6) := by
    unfold saving
    rw [cos_sub, sin_pi_div_six]
    ring
  rw [he] at hd ⊢
  exact sector_bound sq_cos_pi_div_six hb (cos_le_one β) hs hs' hn hv hw hd

end TwoOrientations
#print axioms TwoOrientations.gap_identity
#print axioms TwoOrientations.upper_charge
#print axioms TwoOrientations.lower_charge
#print axioms TwoOrientations.long_inside
#print axioms TwoOrientations.long_above
#print axioms TwoOrientations.sector_bound
#print axioms TwoOrientations.short_section

namespace FewOrientations

/-- A bound for the sum of the two layer costs, after the quadratic
    estimates on f and the cubic lower estimate on the chord. -/
theorem layers {a t s A B J : ℝ} (hs : a+t=s) (ha : a ≤ 4/15)
    (h0 : 0 ≤ s) (hu : s ≤ 5/2) (hA : A ≤ a - a^2/7) (hB : B ≤ t-t^2/7)
    (hJ : s-s^3/24 ≤ J) : A+B ≤ J := by
  have h : 7*s^3 ≤ 24*(a^2+t^2) := by
    by_cases hsmall : s ≤ 12/7
    · have hpair := sq_nonneg (a-t)
      have heq : s^2 = (a+t)^2 := by rw [hs]
      nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hsmall)]
    · have hquad : 0 ≤ s-8/15-7*s^2/24 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hsmall))
          (sub_nonneg.mpr hu)]
      have hb := mul_nonneg (sub_nonneg.mpr ha) h0
      have hbase : s*(s-8/15) ≤ a^2+t^2 := by
        rw [← hs] at hb ⊢
        nlinarith [sq_nonneg a]
      nlinarith [mul_nonneg h0 hquad]
  linarith

/-- The layer estimate using only the saturation bound on the second
    jump when the total turn is large. -/
theorem large_turn {b A B J : ℝ} (hb : 866/1000 ≤ b) (hA : A ≤ 4/15)
    (hB : B ≤ 12*(1-b)) (hJ : 2-1/9 ≤ J) : A+B ≤ J := by
  linarith

/-- Combine the two interface estimates without dividing by J. -/
theorem mixing {d L S M r b : ℝ}
    (hin : (r/6-b)*L ≤ d) (hcut : S-(2*M-r/6)*L ≤ d)
    (hp : b ≤ r/6) (hq : r/6 ≤ 2*M) :
    (r/6-b)*S ≤ (2*M-b)*d := by
  linarith only [mul_le_mul_of_nonneg_left hin (sub_nonneg.mpr hq),
    mul_le_mul_of_nonneg_left hcut (sub_nonneg.mpr hp)]

/-- At 30 degrees the use of D gives a larger coefficient than the
    finite-support estimate with two antipodal labels. -/
theorem thirty_degrees {M D : ℝ} (hM : M < 7179/5000) (h0 : 0 ≤ M)
    (hD : D ≤ 134/1000) :
    (21/400)*(2*M-M*D) < 2/6-M*D := by
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr hD)]

end FewOrientations
#print axioms FewOrientations.layers
#print axioms FewOrientations.large_turn
#print axioms FewOrientations.mixing
#print axioms FewOrientations.thirty_degrees
