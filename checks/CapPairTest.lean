import CapConvolve
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open scoped ContDiff Convolution

namespace Smooth

open scoped Pointwise

variable {K : Set Pt} {z g : Pt → ℝ} {a : ℝ}

def halo (K : Set Pt) := K + Metric.closedBall (0:Pt) 2

theorem bump_support (ha : 0 < a) : Function.support (bump a) ⊆ Metric.ball 0 (2*a) := by
  intro x hx
  rw [Metric.mem_ball,dist_zero_right]
  exact lt_of_not_ge (fun h => hx (bump_zero ha h))

theorem Sample.halo (h : Sample K z) (i : ℕ) :
    Function.support (mix z (bump (step i))) ⊆ Smooth.halo K := by
  have hi : step i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  intro x hx
  obtain ⟨p,hp,q,hq,he⟩ := support_convolution_subset mult hx
  have hr := bump_support (step_pos i) hq
  refine ⟨p,h.inside hp,q,?_,he⟩
  rw [Metric.mem_closedBall]
  exact (Metric.mem_ball.mp hr).le.trans (by linarith)

def areaBudget (K : Set Pt) := volume.real (halo K) * (2*mass)^2

theorem Sample.cost (h : Sample K z) (i k : ℕ) :
    (∫ x, density (mix z (field (step k) (step i) e₁))
        (mix z (field (step k) (step i) e₂)) x) ≤ areaBudget K := by
  have hk := step_pos k
  have hi := step_pos i
  have hf := field_test hk hi e₁
  have hg := field_test hk hi e₂
  have hc : IsCompact (Smooth.halo K) := h.compact.add (isCompact_closedBall _ _)
  rw [gradient_sq (h.mix_test hf) (h.mix_test hg) (by
    rw [h.mix_diff hf,h.mix_diff hg,field_curl hk hi])]
  simp_rw [h.mix_div hk hi]
  have hh := ((h.mix_test (bump_test hk)).smooth.sub (h.mix_test (bump_test hi)).smooth).continuous
  have hc' := (h.mix_test (bump_test hk)).cpt.sub (h.mix_test (bump_test hi)).cpt
  rw [areaBudget,← smul_eq_mul,← integral_indicator_const _ hc.measurableSet]
  have hsq : Integrable (fun x => (mix z (bump (step k)) x - mix z (bump (step i)) x)^2) := by
    simp only [pow_two]
    exact (hh.mul hh).integrable_of_hasCompactSupport hc'.mul_right
  apply integral_mono hsq ((integrableOn_const hc.measure_lt_top.ne).integrable_indicator hc.measurableSet)
  intro x
  by_cases hx : x ∈ Smooth.halo K
  · rw [Set.indicator_of_mem hx]
    exact sq_le_sq.mpr ((abs_sub _ _).trans (by
      rw [abs_of_pos (mul_pos (by norm_num) mass_pos)]
      linarith only [h.mix_mass hk x,h.mix_mass hi x]))
  have h₀ (j : ℕ) : mix z (bump (step j)) x = 0 := by
    by_contra hn
    exact hx (h.halo j hn)
  simp [Set.indicator_of_notMem hx,h₀]

theorem Sample.mix_limit (h : Sample K z) :
    ∀ᵐ x, ∀ᶠ k in atTop, mix z (bump (step k)) x = mass * z x := by
  filter_upwards [h.local_const] with x hx
  obtain ⟨r,hr,hl⟩ := Metric.eventually_nhds_iff_ball.mp hx
  filter_upwards [step_zero.eventually (gt_mem_nhds (half_pos hr))] with k hk
  rw [← bump_mass (step_pos k),← integral_mul_const]
  unfold mix mult
  rw [convolution_mul_swap]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : bump (step k) t = 0
  · simp [ht]
  have he := bump_support (step_pos k) (show t ∈ Function.support (bump (step k)) from ht)
  rw [Metric.mem_ball,dist_zero_right] at he
  have hw : x - t ∈ Metric.ball x r := by
    rw [Metric.mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    linarith
  rw [hl _ hw,mul_comm]

end Smooth

end PlanarLJ.Cap
