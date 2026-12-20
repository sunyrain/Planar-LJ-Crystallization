import CapTraceCover
import CapRimView
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Trace

open Classical Metric
variable {B : Bulk ℝ} {c : Pt → ℝ} {Y : ℕ → Layer} {μ : Measure Pt} {A D : Set Pt}
  {q : ℝ}

open Rim

def square (V : View) (r : ℝ) := {x | V.radial x ≤ r/2}

theorem radial_zero (V : View) : V.radial V.p = 0 := by
  rw [View.radial,V.image_center,norm_zero]

theorem square_closed (V : View) (r : ℝ) : IsClosed (square V r) := by
  have hl : LipschitzWith 2 V.radial :=
    LipschitzWith.of_dist_le_mul (by
      intro x y
      rw [Real.dist_eq]
      simpa using V.radial_lip x y)
  exact isClosed_le hl.continuous continuous_const

theorem radial_upper (V : View) (x : Pt) : V.radial x ≤ 2*dist x V.p := by
  have hh := V.radial_lip x V.p
  rw [radial_zero,sub_zero] at hh
  exact (le_abs_self _).trans hh

theorem square_open (V : View) {r : ℝ} (hr : 0 < r) :
    (interior (square V r)).Nonempty := by
  refine ⟨V.p,mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨r/4,by positivity,fun x hx => ?_⟩)⟩
  change V.radial x ≤ r/2
  linarith only [radial_upper V x,Metric.mem_ball.mp hx]

theorem square_contained (V : View) (r : ℝ) :
    square V r ⊆ closedBall V.p r := by
  intro x hx
  change V.radial x ≤ r/2 at hx
  exact Metric.mem_closedBall.mpr (by linarith only [V.dist_center x,hx])

theorem square_large (V : View) (r : ℝ) :
    closedBall V.p (3*r) ⊆ square V (12*r) := by
  intro x hx
  change V.radial x ≤ 12*r/2
  linarith only [radial_upper V x,Metric.mem_closedBall.mp hx]

theorem zoom {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r => a*r) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  have h₀ : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  exact ⟨by simpa only [mul_zero] using h₀.const_mul a,hr.mono fun _ hp => mul_pos ha hp⟩

def Density (μ : Measure Pt) (V : View) (a : ℝ) :=
  Tendsto (fun r => μ.real (square V r)/r) (𝓝[>] 0) (𝓝 a)

variable {V : View} {a : ℝ}

/-- Density in aligned squares supplies the enlargement condition for
Vitali selection. No doubling bound on general sets is assumed. -/
theorem Density.enlargement [IsFiniteMeasure μ] (h : Density μ V a) (ha : 0 < a) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), μ (closedBall V.p (3*r)) ≤ (100:ENNReal)*μ (square V r) := by
  unfold Density at h
  have ht := h.comp (zoom (by norm_num : (0:ℝ) < 12))
  filter_upwards [self_mem_nhdsWithin,h.eventually_const_lt (half_lt_self ha),
    ht.eventually_lt_const (by linarith : a < 2*a)] with r hr hlo hhi
  change 0 < r at hr
  change μ.real (square V (12*r))/(12*r) < 2*a at hhi
  rw [div_lt_iff₀ (by positivity)] at hhi
  rw [lt_div_iff₀ hr] at hlo
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul,← measureReal_def,← measureReal_def]
  norm_num
  linarith only [hhi,hlo,measureReal_mono (μ := μ) (square_large V r),mul_pos ha hr]

theorem Density.rebate (h : Density μ V a) (ha : 0 < a) (hq : 0 < q) (hq' : q < 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      (1-q)*μ.real (square V ((1+q/4)*r)) ≤ r*a - q/4*a*r := by
  unfold Density at h
  have h₀ : (1-q)*(1+q/4)^2 ≤ 1-q/4 := by
    linarith only [hq,sq_nonneg q,pow_pos hq 3]
  have hp := h.comp (zoom (by positivity : 0 < 1+q/4))
  filter_upwards [self_mem_nhdsWithin,
    hp.eventually_lt_const (by nlinarith only [mul_pos hq ha] : a < (1+q/4)*a)]
    with r hr h₁
  change 0 < r at hr
  change μ.real (square V ((1+q/4)*r))/((1+q/4)*r) < (1+q/4)*a at h₁
  rw [div_lt_iff₀ (by positivity)] at h₁
  linarith only [mul_le_mul_of_nonneg_right h₀ (mul_pos ha hr).le,
    mul_lt_mul_of_pos_left h₁ (sub_pos.mpr hq')]

end Trace

end PlanarLJ.Cap
