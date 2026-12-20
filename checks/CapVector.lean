import CapRadial
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open scoped ContDiff Convolution

namespace Smooth

def field (a b : ℝ) (u x : Pt) :=
  dot u x * (slope a (radiusSq x) - slope b (radiusSq x))

variable {a b : ℝ} {x : Pt}

theorem slope_far (hr : 0 < a) (hx : 2*a ≤ ‖x‖) :
    slope a (radiusSq x) = 1 / radiusSq x := by
  have hh : 2 ≤ radiusSq x/a^2 := (le_div_iff₀ (by positivity)).mpr (by
    nlinarith only [radius_norm x,pow_le_pow_left₀ (by positivity) hx 2,sq_nonneg a])
  rw [slope,ramp_one hh]

theorem field_test (ha : 0 < a) (hb : 0 < b) (u : Pt) : Test (field a b u) := by
  constructor
  · have hq : ContDiff ℝ ∞ radiusSq := by unfold radiusSq; fun_prop
    have hd : ContDiff ℝ ∞ (dot u) := by unfold dot; fun_prop
    exact hd.mul (((slope_smooth ha).comp hq).sub ((slope_smooth hb).comp hq))
  refine exists_compact_iff_hasCompactSupport.mp
    ⟨Metric.closedBall 0 (2*max a b),isCompact_closedBall _ _,fun x hx => ?_⟩
  simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  have h₁ : 2*a ≤ ‖x‖ := by linarith [le_max_left a b]
  have h₂ : 2*b ≤ ‖x‖ := by linarith [le_max_right a b]
  rw [field,slope_far ha h₁,slope_far hb h₂,sub_self,mul_zero]

theorem field_partial (ha : 0 < a) (hb : 0 < b) (u v x : Pt) :
    diff v (field a b u) x =
      dot u v * (slope a (radiusSq x) - slope b (radiusSq x)) +
      2*dot u x * dot x v * (deriv (slope a) (radiusSq x) - deriv (slope b) (radiusSq x)) := by
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
  have hr := (h₁.pow 2).add (h₂.pow 2)
  change HasFDerivAt radiusSq _ x at hr
  have hd := (h₁.const_mul u.1).add (h₂.const_mul u.2)
  change HasFDerivAt (dot u) _ x at hd
  have h (r : ℝ) (hp : 0 < r) :=
    (((contDiff_infty_iff_deriv.mp (slope_smooth hp)).1 (radiusSq x)).hasDerivAt).comp_hasFDerivAt x hr
  have hv := hd.mul ((h a ha).sub (h b hb))
  change HasFDerivAt (field a b u) _ x at hv
  rw [diff,hv.fderiv]
  simp [dot,Function.comp_apply]
  ring

theorem field_curl (ha : 0 < a) (hb : 0 < b) :
    diff e₂ (field a b e₁) = diff e₁ (field a b e₂) := by
  ext x
  rw [field_partial ha hb,field_partial ha hb]
  simp only [dot,e₁,e₂,one_mul,zero_mul,mul_one,mul_zero,add_zero,zero_add]
  ring

theorem field_div (ha : 0 < a) (hb : 0 < b) (x : Pt) :
    divergence (field a b e₁) (field a b e₂) x = bump a x - bump b x := by
  rw [divergence,field_partial ha hb,field_partial ha hb]
  have h₁ := slope_rule ha (radiusSq x)
  have h₂ := slope_rule hb (radiusSq x)
  simp only [dot,e₁,e₂,one_mul,zero_mul,mul_one,mul_zero,add_zero,zero_add,bump,radiusSq] at *
  rw [mul_div_assoc,mul_div_assoc,← h₁,← h₂]
  ring

end Smooth

end PlanarLJ.Cap
