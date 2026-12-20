import CapSpeedSquare
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Speed

variable {v d h ρ x y t R M : ℝ}

/-- Here v = √3 y / x, ρ = √3 R / x and d = y' / x. -/
structure Motion (v ρ d : ℝ) : Prop where
  sector : |v| < 1
  lower : 3+v^2 ≤ 2*ρ
  cap : ρ ≤ 2
  vertical : 6*(1-|v|)*d = 3+v^2-ρ^2

/-- h = √3 tan φ for a supporting normal making angle φ with the
sector axis. Only one of the two sector endpoints is needed. -/
structure Plane (v ρ h : ℝ) : Prop where
  corner : (3-v)*h ≤ 3*(1+v)
  endpoint : ρ*(3+h) ≤ 2*(3+h*v)

theorem Motion.flip (a : Motion v ρ d) : Motion (-v) ρ d :=
  ⟨by simpa using a.sector,by simpa using a.lower,a.cap,by simpa using a.vertical⟩

private theorem aux_upper (hv : |v| ≤ 1) : upper v ≤ (1+|v|)/6 := by
  unfold upper
  have hs : v^2 ≤ 1 := by nlinarith only [hv,abs_nonneg v,sq_abs v]
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+|v| by positivity)]

theorem Motion.diff (a : Motion v ρ d) :
    6*(1-|v|)*(upper v-d) = (ρ-(3+v^2)/2)*(ρ+(3+v^2)/2) := by
  unfold upper
  linear_combination -a.vertical - (3+v^2)/4 * sq_abs v

theorem Motion.d_le (a : Motion v ρ d) : d ≤ upper v := by
  have hl : (3+v^2)/2 ≤ ρ := by linarith only [a.lower]
  have hh := mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ ρ+(3+v^2)/2 by nlinarith only [hl])
  rw [← a.diff] at hh
  have ht := sub_pos.mpr a.sector
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by positivity))

theorem Motion.d_abs (a : Motion v ρ d) : |d| ≤ (1+|v|)/6 := by
  refine abs_le.mpr ⟨?_,a.d_le.trans (aux_upper a.sector.le)⟩
  have ht := sub_pos.mpr a.sector
  apply le_of_mul_le_mul_left _ (show 0 < 6*(1-|v|) by positivity)
  have hu : ρ^2 ≤ 4 := by nlinarith only [a.cap,a.lower]
  rw [a.vertical]
  linarith only [hu,sq_abs v]

theorem Motion.support_gap (a : Motion v ρ d) (b : Plane v ρ h) (hn : 0 ≤ h) :
    3*(3+h)*(1-|v|)*(upper v-d) ≤ (1-v)*(3-v)*(slope v-h) := by
  have hl := abs_lt.mp a.sector
  have ht : 3*(1+v) = (3-v)*slope v := by
    have : 0 < 3-v := by linarith only [hl.2]
    unfold slope
    field_simp
  have hb : 2*(3+h)*(ρ-(3+v^2)/2) ≤ (1-v)*(3-v)*(slope v-h) := by
    linear_combination 2 * b.endpoint + (1-v) * ht
  have hg : ρ+(3+v^2)/2 ≤ 4 := by linarith only [a.lower,a.cap]
  have hp : 0 ≤ (3+h)*(ρ-(3+v^2)/2) :=
    mul_nonneg (by positivity) (by linarith only [a.lower])
  linear_combination hb + (3+h)/2 * a.diff + 1/2 * mul_le_mul_of_nonneg_left hg hp

end Speed

end PlanarLJ.Cap
