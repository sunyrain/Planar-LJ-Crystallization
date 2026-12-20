import CapCompactLimit
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open scoped ContDiff Convolution

namespace Smooth

variable {K : Set Pt} {Z : ℕ → Pt → ℝ} {C : ℝ} {η : ℕ → ℝ} {z g : Pt → ℝ}

theorem norm_separation (f v : Lp ℝ 1 (volume : Measure Pt))
    (hf : ⇑f =ᵐ[volume] z) (hg : ⇑v =ᵐ[volume] g) :
    dist f v = separation z g := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f v,hf,hg] with x hx h₁ h₂
  rw [hx,Pi.sub_apply,h₁,h₂,Real.norm_eq_abs]

theorem complete (h : ∀ n, Integrable (Z n))
    (hs : Tendsto (fun p : ℕ × ℕ => separation (Z p.1) (Z p.2)) atTop (𝓝 0)) :
    ∃ f, Integrable f ∧ Tendsto (fun n => separation (Z n) f) atTop (𝓝 0) := by
  let F (n) := (h n).toL1 (Z n)
  have hF (n) : ⇑(F n) =ᵐ[volume] Z n := (h n).coeFn_toL1
  have hc : _root_.CauchySeq F := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    apply hs.congr'
    exact Eventually.of_forall fun p => (norm_separation _ _ (hF _) (hF _)).symm
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨g,L1.integrable_coeFn g,?_⟩
  apply (tendsto_iff_dist_tendsto_zero.mp hg).congr'
  exact Eventually.of_forall fun n => norm_separation (F n) g (hF _) EventuallyEq.rfl

/-- Strong L¹ compactness for a bounded sample with a measure bound
and vanishing L² gradient error, tested against smooth vector fields.
The proof uses compact radial fields and integration by parts. -/
theorem compact (h : ∀ n, Sample K (Z n)) (hw : ∀ n, Weak (Z n) C (η n))
    (he : Tendsto η atTop (𝓝 0)) :
    ∃ (u : ℕ → ℕ) (f : Pt → ℝ), StrictMono u ∧ Integrable f ∧
      Tendsto (fun n => separation (Z (u n)) f) atTop (𝓝 0) := by
  obtain ⟨u,hu,hc⟩ := extract_low h
  have hs (n : ℕ) := h (u n)
  have ht := square_limit hs (fun n => hw (u n)) (he.comp hu.tendsto_atTop) hc
  obtain ⟨f,hf,hf'⟩ := complete (fun n => (hs n).integrable) (strong_limit hs ht)
  exact ⟨u,f,hu,hf,hf'⟩

end Smooth

end PlanarLJ.Cap
