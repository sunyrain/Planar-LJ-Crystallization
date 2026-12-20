import CapPushSum
import CapTagLimit
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open scoped ContDiff
open Smooth

/-- The distributional circulation of z dz̄, paired with a complex test.
The sign corresponds to transporting a counterclockwise edge current
to a vertex and subtracting the closed, weighted edge sum. -/
def curlDual (z : Pt → Pt) (F : Pt → ℂ) :=
  dual (Prod.fst ∘ z) (diff e₂ (Complex.re ∘ F)) +
  dual (Prod.fst ∘ z) (diff e₁ (Complex.im ∘ F)) +
  dual (Prod.snd ∘ z) (diff e₂ (Complex.im ∘ F)) -
  dual (Prod.snd ∘ z) (diff e₁ (Complex.re ∘ F))

/-- A continuum identity only. Neither the mesh nor any atomic energy
appears in the identification of the polar of the limit. -/
def IsCurl (z : Pt → Pt) (V : Measure Pt) (p : Pt → ℂ) : Prop :=
  ∀ F : Pt → ℂ, ContDiff ℝ ∞ F → HasCompactSupport F →
    curlDual z F = ∫ x, testPair (F x) (p x) ∂V

variable {F : Pt → ℂ} {h : ℕ → ℕ} {Y : ℕ → Layer} {z : Pt → Pt}

theorem smooth_lip (hc : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) :
    ∃ L, Lip F L := by
  obtain ⟨L,hL⟩ := (hk.fderiv ℝ).exists_bound_of_continuous
    (hc.fderiv_right (m := ∞) (by simp)).continuous
  refine ⟨L,(norm_nonneg _).trans (hL 0),fun x y => ?_⟩
  rw [dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hc.differentiable (by simp) x) (fun x _ => hL x)
    (Set.mem_univ y) (Set.mem_univ x)

theorem components (hc : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) :
    Test (Complex.re ∘ F) ∧ Test (Complex.im ∘ F) :=
  ⟨⟨Complex.reCLM.contDiff.comp hc,hk.comp_left (map_zero Complex.reCLM)⟩,
    ⟨Complex.imCLM.contDiff.comp hc,hk.comp_left (map_zero Complex.imCLM)⟩⟩

theorem curlDual_tendsto (hz : Converges (tags h Y) z)
    (hc : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) :
    Tendsto (fun j => curlDual (tags h Y j) F) atTop (𝓝 (curlDual z F)) := by
  obtain ⟨hu,hv⟩ := components hc hk
  have h₁ (j) : Integrable (Prod.fst ∘ tags h Y j) :=
    tag_integrable _ _ _ Prod.fst rfl (fun u => Complex.abs_re_le_norm (asComplex u))
  have h₂ (j) : Integrable (Prod.snd ∘ tags h Y j) :=
    tag_integrable _ _ _ Prod.snd rfl (fun u => Complex.abs_im_le_norm (asComplex u))
  exact (((dual_continuous h₁ hz.regular.fst hz.first (hu.partialD e₂)).add
    (dual_continuous h₁ hz.regular.fst hz.first (hv.partialD e₁))).add
    (dual_continuous h₂ hz.regular.snd hz.second (hv.partialD e₂))).sub
    (dual_continuous h₂ hz.regular.snd hz.second (hu.partialD e₁))

end PlanarLJ.Cap.Push
