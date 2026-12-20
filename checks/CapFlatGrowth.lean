import CapFlatError
import CapFlatAE
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Push.Chain

open Smooth Classical
variable {μ : Measure Pt} {f g : Pt → ℝ} {x v : Pt} {K C : ℝ}

open Metric
variable [IsFiniteMeasure μ]

private theorem scale_double :
    Tendsto (fun r => 2*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.const_mul 2,
    hr.mono fun _ h => mul_pos (by norm_num) h⟩

theorem Entry.local_bound (A : Entry μ v f) (hf : ∀ᵐ u, |f u| ≤ 1)
    (x : Pt) {r : ℝ} (hr : 0 < r) :
    |A.d x| * μ.real (closedBall x r) ≤
    r * (∫ u, |diff v cutoff u|) + ∫ u in closedBall x (2*r), |A.d u-A.d x| ∂μ := by
  have ht := rescale_test cutoff_test x hr
  have h₁ := carrier_bound A hf ht
  rw [rescale_abs_diff cutoff_test x hr] at h₁
  have h₂ := local_error A.integrable ht (fun u => by
    rw [abs_of_nonneg (cutoff_full x hr u).1]
    exact (cutoff_full x hr u).2) (cutoff_support x hr)
  apply (mul_le_mul_of_nonneg_left (cutoff_dominates (μ:=μ) x hr) (abs_nonneg (A.d x))).trans
  have hp := measureReal_nonneg.trans (cutoff_dominates (μ := μ) x hr)
  rw [integral_mul_const] at h₂
  rw [mul_comm,← abs_of_nonneg hp,← abs_mul]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem Entry.growth (A : Entry μ v f) (hf : ∀ᵐ u, |f u| ≤ 1)
    (hd : Differentiates μ A.d x) (hx : A.d x ≠ 0) : LinearGrowth μ x := by
  have hp := abs_pos.mpr hx
  let C := ∫ u, |diff v cutoff u|
  have hC : 0 ≤ C := integral_nonneg (fun _ => abs_nonneg _)
  apply growth_of_doubling (div_nonneg hC hp.le)
  filter_upwards [self_mem_nhdsWithin,
    scale_double.eventually (hd (|A.d x|/4) (by positivity))] with r hr h
  apply le_of_mul_le_mul_left _ hp
  have he : |A.d x| * (C/|A.d x| * r) = r*C := by field_simp
  rw [mul_add,he]
  unfold C
  linarith only [A.local_bound hf x hr,h]

/-- At almost every site with a nonzero derivative density, all
integrable data have first-order oscillation o(r). The null set
may depend on g, so no differentiation basis is assumed for free. -/
theorem Entry.ae_flat (A : Entry μ v f) (hf : ∀ᵐ u, |f u| ≤ 1) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, A.d x ≠ 0 → Flat μ g x := by
  filter_upwards [differentiates_ae A.integrable,differentiates_ae hg] with x ha hb
  exact fun hx => (A.growth hf ha hx).flat hb

end Push.Chain

end PlanarLJ.Cap
