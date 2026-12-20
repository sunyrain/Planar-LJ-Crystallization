import SignLapBounds
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

open Laplace

variable {B : Bulk ℝ} {s x : ℝ}

/-- Each monomial's first derivative is increasing. In particular no
derivative or second moment at the singular endpoint has to exist. -/
theorem Laplace.slope_mono (hb : B.correct) (p : ℤ) (hs : 0 < s) (hx : s ≤ x) :
    wJ B p 1 s ≤ wJ B p 1 x := by
  obtain ⟨ha,ha'⟩ := density_int hb p 1 hs
  obtain ⟨hc,hc'⟩ := density_int hb p 1 (hs.trans_le hx)
  rw [← ha',← hc']
  apply integral_mono_ae ha hc
  filter_upwards [small_pos] with y hy
  rw [density_exp _ _ _ _ hy.1,density_exp _ _ _ _ hy.1,pow_one]
  have hn := decay_dir hb hy
  exact mul_le_mul_of_nonpos_left (Real.exp_monotone (mul_le_mul_of_nonpos_left hx hn))
    (mul_nonpos_of_nonpos_of_nonneg hn (zpow_pos hy.1 p).le)

theorem Laplace.wJ_at_start (hb : B.correct) (p : ℕ) (hs : 0 < s) :
    wJ B p 0 s ≤ 1/((p:ℝ)+1) := by
  obtain ⟨ha,ha'⟩ := density_int hb p 0 hs
  have hc : Continuous (fun y : ℝ => y^p) := continuous_id.pow _
  have ht : (∫ y, y^p ∂smallMeasure) = 1/((p:ℝ)+1) := by
    rw [smallMeasure,← intervalIntegral.integral_of_le zero_le_one,integral_pow]
    simp
  rw [← ha',← ht]
  apply integral_mono_ae ha hc.integrableOn_Ioc
  filter_upwards [small_pos] with y hy
  rw [density_exp _ _ _ _ hy.1,pow_zero,one_mul,zpow_natCast]
  exact mul_le_of_le_one_right (pow_nonneg hy.1.le _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (decay_dir hb hy) hs.le))

theorem Laplace.first_origin (hb : B.correct) (hs : 0 < s) :
    -(qScale B/4) ≤ wJ B 4 1 s := by
  have hu := wJ_bound hb 4 1 hs le_rfl
  norm_num at hu
  have he := wJ_at_start hb 3 hs
  norm_num at he
  linarith only [(abs_le.mp hu).1,mul_le_mul_of_nonneg_left he (qScale_pos hb).le]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem Laplace.second_origin (hb : B.correct) :
    1.1 ≤ a₀ B * (-(qScale B/4)) - c₀ B * wJ B 1 1 0.02 := by
  have hs : (0:ℝ) < 0.02 := by norm_num
  have ha : (BallR.frac 2 100).Holds 0.02 := by
    norm_num [BallR.Holds,BallR.frac,BallR.scale]
  have hu := init_ok hb 1 hs ha (depth := 48) (by decide +kernel)
  have hw := (pair_ok hb 1 1 hs ha (by decide +kernel) hu).1
  have hc := ((((edge_ok hb).mul ha).checked (by decide +kernel)).mul hw)
  rw [reducedJ,mul_div_cancel₀ _ (Real.exp_pos _).ne'] at hc
  have hd := (qScale_ok hb).divNat (by decide +kernel : 0 < 4)
  rw [Nat.cast_ofNat] at hd
  have h₁ : (BallR.frac 11 10).Holds 1.1 := by
    norm_num [BallR.Holds,BallR.frac,BallR.scale]
  exact h₁.le (((coreA_ok hb).mul hd.neg).sub ((coreC_ok hb).mul hc)) (by decide +kernel)

/-- Lower bound for the true spectral Laplace derivative on the entire
initial interval, by testing just the right endpoint of one monomial. -/
theorem lap_origin (hb : B.correct) (hs : 0 < s) (hx : s ≤ 0.02) :
    1.1 ≤ lapJet B true 1 s := by
  obtain ⟨_,_,ha,hc,_⟩ := scale_bounds hb
  exact (second_origin hb).trans (sub_le_sub (mul_le_mul_of_nonneg_left (first_origin hb hs) ha.le)
    (mul_le_mul_of_nonneg_left (slope_mono hb 1 hs hx) (ha.le.trans hc)))

end Interpolation

end PlanarLJ.Spectral
