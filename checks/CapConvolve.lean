import CapScale
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open scoped ContDiff Convolution

namespace Smooth

abbrev mult := ContinuousLinearMap.mul ℝ ℝ

/-- Convolve a bounded sample with a scalar test. -/
def mix (z f : Pt → ℝ) := z ⋆[mult, volume] f

structure Sample (K : Set Pt) (z : Pt → ℝ) : Prop where
  compact : IsCompact K
  inside : Function.support z ⊆ K
  integrable : Integrable z
  bound : ∀ x, |z x| ≤ 1
  local_const : ∀ᵐ x, z =ᶠ[𝓝 x] fun _ => z x

variable {K : Set Pt} {z f g : Pt → ℝ} {a b : ℝ} {k i : ℕ}

theorem Sample.cpt (h : Sample K z) : HasCompactSupport z :=
  HasCompactSupport.of_support_subset_isCompact h.compact h.inside

theorem Sample.mix_test (h : Sample K z) (hf : Test f) : Test (mix z f) :=
  ⟨hf.cpt.contDiff_convolution_right mult h.integrable.locallyIntegrable hf.smooth,
   h.cpt.convolution mult hf.cpt⟩

theorem Sample.mix_diff (h : Sample K z) (hf : Test f) (v : Pt) :
    diff v (mix z f) = mix z (diff v f) := by
  ext x
  have h₁ := hf.cpt.hasFDerivAt_convolution_right mult h.integrable.locallyIntegrable
    (hf.smooth.of_le (by simp)) x
  unfold diff mix
  rw [h₁.fderiv,convolution_precompR_apply mult h.integrable.locallyIntegrable
    (hf.cpt.fderiv ℝ) (hf.smooth.continuous_fderiv (by simp))]

theorem Sample.mix_integrable (h : Sample K z) (hf : Test f) (x : Pt) :
    Integrable (fun t => z t * f (x-t)) :=
  hf.cpt.convolutionExists_right mult h.integrable.locallyIntegrable hf.smooth.continuous x

theorem mix_eq (z f : Pt → ℝ) (x : Pt) :
    mix z f x = ∫ t, z t * f (x-t) := rfl

theorem Sample.mix_div (h : Sample K z) (ha : 0 < a) (hb : 0 < b) (x : Pt) :
    divergence (mix z (field a b e₁)) (mix z (field a b e₂)) x =
      mix z (bump a) x - mix z (bump b) x := by
  have h₁ := field_test ha hb e₁
  have h₂ := field_test ha hb e₂
  rw [divergence,h.mix_diff h₁,h.mix_diff h₂,mix_eq,mix_eq,mix_eq,mix_eq,
      ← integral_add (h.mix_integrable (h₁.partialD e₁) x) (h.mix_integrable (h₂.partialD e₂) x),
      ← integral_sub (h.mix_integrable (bump_test ha) x) (h.mix_integrable (bump_test hb) x)]
  apply integral_congr_ae
  filter_upwards with t
  rw [← mul_add,← mul_sub,← field_div ha hb]
  rfl

theorem Sample.mix_bound (h : Sample K z) (hf : Test f) (x : Pt) :
    |mix z f x| ≤ ∫ t, |f t| := by
  rw [← Real.norm_eq_abs,mix_eq,← integral_sub_left_eq_self (fun t => |f t|) volume x]
  apply norm_integral_le_of_norm_le (hf.integrable.abs.comp_sub_left x)
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (h.bound _)

theorem Sample.mix_mass (h : Sample K z) (ha : 0 < a) (x : Pt) :
    |mix z (bump a) x| ≤ mass := by
  have hb := h.mix_bound (bump_test ha) x
  simp_rw [abs_of_nonneg (bump_nonneg a _),bump_mass ha] at hb
  exact hb

theorem Sample.mix_small (h : Sample K z) (hik : i ≤ k) (u x : Pt) :
    |mix z (field (step k) (step i) u) x| ≤ step i * budget u := by
  refine (h.mix_bound (field_test (step_pos k) (step_pos i) u) x).trans
    ((field_norm hik u).trans ?_)
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (step_pos _).le) (budget_nonneg u)

end Smooth

end PlanarLJ.Cap
