import CapPushMoment
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

/-- Density of the negative distributional derivative in direction v.
The sign makes the test formula free of negations. -/
def Carries (μ : Measure Pt) (v : Pt) (f A : Pt → ℝ) : Prop :=
  ∀ φ : Pt → ℝ, Test φ → (∫ x, f x * diff v φ x) = ∫ x, φ x * A x ∂μ

variable {μ : Measure Pt} {v : Pt} {f g A B φ : Pt → ℝ}

theorem Carries.unique (hf : Carries μ v f A) (hg : Carries μ v g B)
    (ha : Integrable A μ) (hb : Integrable B μ) (he : f =ᵐ[volume] g) :
    A =ᵐ[μ] B := by
  apply eq_of_tests ha hb
  intro ψ hψ
  rw [← hf ψ hψ,← hg ψ hψ]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

theorem int_test (hf : Integrable f μ) (hφ : Test φ) :
    Integrable (fun x => f x * φ x) μ := by
  simp_rw [mul_comm (f _)]
  exact hf.bdd_mul hφ.smooth.continuous.aestronglyMeasurable
    (hφ.cpt.exists_bound_of_continuous hφ.smooth.continuous)

/-- In the mixed term, the odd derivative of the even kernel moves
across the pairing. Both factors need only be integrable. -/
theorem avg_exchange (hf : Integrable f) (hg : Integrable g) (n : ℕ) (v : Pt) :
    (∫ x, f x * diff v (avg n g) x) = -∫ y, g y * diff v (avg n f) y := by
  let D := diff v (kernel n)
  let H := fun x y : Pt => f x * (g y * D (x-y))
  have hi : Integrable (Function.uncurry H) (volume.prod volume) := by
    have hc := (kernel_test n).partialD v
    obtain ⟨C,hC⟩ := hc.cpt.exists_bound_of_continuous hc.smooth.continuous
    have hu : Continuous (fun z : Pt × Pt => D (z.1-z.2)) :=
      hc.smooth.continuous.comp (continuous_fst.sub continuous_snd)
    apply ((hf.mul_prod hg).bdd_mul hu.aestronglyMeasurable ⟨C,fun z => hC _⟩).congr
    filter_upwards with z
    simp only [Function.uncurry,H]
    ring
  rw [avg_diff hg,avg_diff hf]
  simp_rw [mix_eq,← integral_const_mul]
  rw [integral_integral_swap (f := H) hi,← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have he : D (x-y) = -D (y-x) := by rw [← kernel_odd n v (y-x),neg_sub]
  dsimp only [H]
  rw [he]
  unfold D
  ring

theorem Carries.avg_pair (ha : Carries μ v f A) (hb : Carries μ v g B)
    (hf : Bounded f) (hg : Bounded g) (hφ : Test φ) (n : ℕ) :
    (∫ x, avg n g x * (f x * diff v φ x)) =
      (∫ x, (φ x * A x) * avg n g x ∂μ) +
      ∫ x, avg n (fun y => f y * φ y) x * B x ∂μ := by
  have hu := avg_smooth hg.integrable n
  have hv : Test (fun x => φ x * avg n g x) := ⟨hφ.smooth.mul hu,hφ.cpt.mul_right⟩
  have hw : Test (fun x => φ x * diff v (avg n g) x) := by
    let L : (Pt →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    exact ⟨hφ.smooth.mul (L.contDiff.comp (hu.fderiv_right (m := ∞) (by simp))),hφ.cpt.mul_right⟩
  have hi : Integrable (fun x => avg n g x * (f x * diff v φ x)) :=
    (int_test hf.integrable (hφ.partialD v)).bdd_mul hu.continuous.aestronglyMeasurable
      ⟨1,fun x => by rw [Real.norm_eq_abs]; exact avg_bound hg.unit _ x⟩
  have hj : Integrable (fun x => (f x * φ x) * diff v (avg n g) x) := by
    simp_rw [mul_assoc]
    exact int_test hf.integrable hw
  have hd (x : Pt) : f x * diff v (fun y => φ y * avg n g y) x =
      avg n g x * (f x * diff v φ x) + (f x * φ x) * diff v (avg n g) x := by
    simp only [diff,fderiv_fun_mul (hφ.differentiable x) (hu.differentiable (by simp) x),
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have he := ha _ hv
  simp_rw [hd,show ∀ x, φ x * avg n g x * A x = (φ x * A x) * avg n g x by intro x; ring] at he
  have hq := int_test hf.integrable hφ
  have hr : HasCompactSupport (fun x => f x * φ x) := hφ.cpt.mul_left
  rw [integral_add hi hj,avg_exchange hq hg.integrable,hb _ (avg_test hq hr n)] at he
  linarith only [he]

end Chain
end PlanarLJ.Cap.Push
