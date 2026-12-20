import SignProofPoint
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Short

/-- The nonconstant part of the second divided differences of
0.1577*t^6 + 0.31*t^8 at t = 6/5 has only positive coefficients. -/
private def rest (t : ℝ) :=
  5.7182976*t + 3.895344*t^2 + 2.5212*t^3 + 1.4969*t^4 + 0.744*t^5 + 0.31*t^6

private theorem algebraic {t m : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1.31)
    (hm : 0.135 ≤ m) (hn : m ≤ 0.15) :
    1/2000 ≤ 44*t^2 + 52 - 94.6275*t - 0.1577*(t^2)^3 - 0.31*(t^2)^4 +
      (m-0.135)*(t^2-1.44)*(t^2)^3 := by
  let d := t - 1.2
  let u := (m-0.135)*(t+1.2)*t^6
  let q := 0.268236768 - u
  have hp : 0 ≤ u :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) (by positivity)) (by positivity)
  have hq : 0 ≤ q := by
    apply sub_nonneg.mpr
    calc
      u ≤ (0.15-0.135)*(1.31+1.2)*1.31^6 := by unfold u; gcongr
      _ ≤ _ := by norm_num
  have hq' : q ≤ 0.27 := by unfold q; linarith only [hp]
  have hr : 0 ≤ 28.88538112 - rest t := by
    apply sub_nonneg.mpr
    calc
      _ ≤ rest 1.31 := by unfold rest; gcongr
      _ ≤ _ := by norm_num [rest]
  have he : 44*t^2 + 52 - 94.6275*t - 0.1577*(t^2)^3 - 0.31*(t^2)^4 +
      (m-0.135)*(t^2-1.44)*(t^2)^3 =
      (7*d^2 - q*d + 0.0031670656) + d^2*(28.88538112 - rest t) := by
    unfold q u d rest
    ring
  rw [he]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (sq_nonneg _) hr)
  nlinarith only [sq_nonneg (14*d-q),pow_le_pow_left₀ hq hq' 2]

private theorem obstacle {s m : ℝ} (hs : 0 < s) (hu : s ≤ (131/100:ℝ)^2)
    (hm : 0.135 ≤ m) (hn : m ≤ 0.15) :
    1/2000 ≤ 44*s + 52 - (72+16*Real.sqrt 2)*Real.sqrt s - 0.1577*s^3 - 0.31*s^4 +
      (m-0.135)*(s-1.44)*s^3 := by
  have ht : Real.sqrt s ≤ 1.31 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hb : Real.sqrt 2 ≤ 1.41421875 := Real.sqrt_le_iff.mpr (by norm_num)
  have hc : 72 + 16*Real.sqrt 2 ≤ 94.6275 := by linarith
  have he := algebraic (Real.sqrt_nonneg _) ht hm hn
  rw [Real.sq_sqrt hs.le] at he
  linarith only [he,mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg s)]

variable {B : Bulk ℝ} {p : ProfileJet} {s : ℝ}

private theorem gap_eq (hs : 0 < s) (m : ℝ) :
    s^4*overlapGap B p s = s^3*(margin B p s - (0.0367+m*(s-1.44))) +
      (44*s + 52 - (72+16*Real.sqrt 2)*Real.sqrt s - 0.1577*s^3 - 0.31*s^4 +
        (m-0.135)*(s-1.44)*s^3) := by
  have hr : 2*Real.sqrt (s/2) = Real.sqrt 2*Real.sqrt s := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),show 2*s = 4*(s/2) by ring,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by norm_num [Real.sqrt_eq_iff_eq_sq]]
  have he : (Real.sqrt (s/2)-1)^2 = s/2 + 1 - 2*Real.sqrt (s/2) := by
    nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ s/2)]
  rw [overlapGap,penal,he,hr,margin,scaled,Dcost]
  field_simp
  ring

/-- A uniform positive margin on the entire short interval. The tangent
at (6/5)² uses the same curvature bound as the zero tangent at 1. -/
theorem overlap_from_support {K : Kernel} (h : SignLaw B K p) (hp : Tracks B p)
    (hc : ∀ x : ℝ, (855/1000:ℝ)^2 ≤ x → x ≤ (131/100:ℝ)^2 → 0 ≤ shortCurve B p x)
    (hl : (855/1000:ℝ)^2 ≤ s) (hu : s ≤ (131/100:ℝ)^2) :
    1/2000 ≤ s^4 * overlapGap B p s := by
  have hs : 0 < s := by linarith
  have ht := support h hc (a := 1.44) (s := s) (by norm_num [Set.mem_Icc]) ⟨hl,hu⟩
  obtain ⟨hv,hm,hn⟩ := support_at h.bulk hp
  have he := (add_le_add hv le_rfl).trans ht
  rw [gap_eq hs (tangent B p 1.44)]
  exact le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg hs.le _) (sub_nonneg.mpr he))
    (obstacle hs hu hm hn)

end Short

theorem overlap_check {B : Bulk ℝ} {p : ProfileJet} {K : Kernel}
    (h : SignLaw B K p) (hp : Tracks B p)
    (hc : ∀ x : ℝ, (855/1000:ℝ)^2 ≤ x → x ≤ (131/100:ℝ)^2 → 0 ≤ shortCurve B p x)
    (s : ℝ) (hs : (12091/10000:ℝ)^2 ≤ s) (hu : s ≤ (131/100:ℝ)^2) :
    0 ≤ overlapGap B p s := by
  have ht := Short.overlap_from_support h hp hc (by linarith) hu
  exact nonneg_of_mul_nonneg_right (by linarith only [ht]) (pow_pos (by linarith : 0 < s) 4)

end Interpolation

end PlanarLJ.Spectral
