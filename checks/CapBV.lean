import CapCompact
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open scoped ContDiff Convolution

namespace Smooth

variable {Z : ℕ → Pt → ℝ} {C : ℝ} {η : ℕ → ℝ} {z g f : Pt → ℝ}

/-- Bounded distributional variation, using real compactly supported
smooth tests with the sum of the two component magnitudes. -/
def Variation (z : Pt → ℝ) (C : ℝ) : Prop :=
  ∀ f g : Pt → ℝ, Test f → Test g → ∀ R : ℝ, (∀ x, |f x| + |g x| ≤ R) →
    |dual z (divergence f g)| ≤ C*R

theorem dual_continuous (hi : ∀ n, Integrable (Z n)) (hz : Integrable z)
    (ht : Tendsto (fun n => separation (Z n) z) atTop (𝓝 0)) (hf : Test f) :
    Tendsto (fun n => dual (Z n) f) atTop (𝓝 (dual z f)) := by
  obtain ⟨D,hD⟩ := hf.cpt.exists_bound_of_continuous hf.smooth.continuous
  have hu (v : Pt → ℝ) (hv : Integrable v) : Integrable (fun x => v x * f x) := by
    simp_rw [mul_comm _ (f _)]
    exact hv.bdd_mul hf.integrable.aestronglyMeasurable ⟨D,hD⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have h := ht.mul_const D
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => dist_nonneg) (fun n => ?_)
  unfold dual separation
  rw [dist_eq_norm,← integral_sub (hu _ (hi n)) (hu _ hz),← integral_mul_const]
  apply norm_integral_le_of_norm_le (((hi n).sub hz).abs.mul_const _)
  filter_upwards with x
  rw [← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)

theorem variation_limit (hi : ∀ n, Integrable (Z n)) (hz : Integrable z)
    (ht : Tendsto (fun n => separation (Z n) z) atTop (𝓝 0))
    (hw : ∀ n, Weak (Z n) C (η n)) (he : Tendsto η atTop (𝓝 0)) : Variation z C := by
  intro f g hf hg R hR
  have hd : Test (divergence f g) := (hf.partialD e₁).plus (hg.partialD e₂)
  have hr := (he.mul_const (Real.sqrt (∫ x, density f g x))).const_add (C*R)
  rw [zero_mul,add_zero] at hr
  exact le_of_tendsto_of_tendsto' (dual_continuous hi hz ht hd).abs hr
    (fun n => (hw n).test _ _ hf hg _ hR)

theorem in_measure (hi : ∀ n, Integrable (Z n)) (hz : Integrable z)
    (ht : Tendsto (fun n => separation (Z n) z) atTop (𝓝 0)) :
    TendstoInMeasure volume Z atTop z := by
  let F (n) := (hi n).toL1 (Z n)
  have ha : Tendsto F atTop (𝓝 (hz.toL1 z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    exact (norm_separation (F n) (hz.toL1 z) (hi n).coeFn_toL1 hz.coeFn_toL1).symm
  exact (tendstoInMeasure_of_tendsto_Lp ha).congr (fun n => (hi n).coeFn_toL1) hz.coeFn_toL1

end Smooth

end PlanarLJ.Cap
