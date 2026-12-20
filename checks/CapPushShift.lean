import CapPushPure
import CapFlat
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

open Metric
open Classical

/-- Two densities for the negative gradient of a scalar field. -/
structure Slope (μ : Measure Pt) (f A B : Pt → ℝ) : Prop where
  field : Integrable f
  fst : Integrable A μ
  snd : Integrable B μ
  along₁ : Carries μ e₁ f A
  along₂ : Carries μ e₂ f B

variable {μ : Measure Pt} {f g A B φ : Pt → ℝ} {h p : Pt} {r : ℝ}

namespace Slope

theorem direction (H : Slope μ f A B) (v : Pt) :
    Carries μ v f (fun x => v.1*A x + v.2*B x) := by
  intro ψ hψ
  have he (x : Pt) : diff v ψ x = v.1*diff e₁ ψ x + v.2*diff e₂ ψ x := by
    have hm : v.1 • e₁ + v.2 • e₂ = v := by ext <;> simp [e₁,e₂]
    unfold diff
    rw [← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add,hm]
  have h₁ : Integrable (fun x => ψ x * A x) μ := by
    simp_rw [mul_comm (ψ _)]
    exact int_test H.fst hψ
  have h₂ : Integrable (fun x => ψ x * B x) μ := by
    simp_rw [mul_comm (ψ _)]
    exact int_test H.snd hψ
  simp_rw [he,mul_add,mul_left_comm (f _) v.1,mul_left_comm (f _) v.2,
    mul_left_comm (ψ _) v.1,mul_left_comm (ψ _) v.2]
  rw [integral_add ((int_test H.field (hψ.partialD e₁)).const_mul _)
      ((int_test H.field (hψ.partialD e₂)).const_mul _),
    integral_add (h₁.const_mul _) (h₂.const_mul _)]
  simp_rw [integral_const_mul,H.along₁ ψ hψ,H.along₂ ψ hψ]

private theorem derivative (H : Slope μ f A B) (hφ : Test φ) (h : Pt) (s : ℝ) :
    HasDerivAt (fun t : ℝ => mix f φ (t • h))
      (-(∫ y, φ (s • h - y) * (h.1*A y+h.2*B y) ∂μ)) s := by
  let ψ := φ ∘ (fun x => s • h - x)
  have hψ : Test ψ := ⟨hφ.smooth.comp (contDiff_const.sub contDiff_id),
    hφ.cpt.comp_homeomorph (Homeomorph.subLeft _)⟩
  have he (x : Pt) : diff h ψ x = -diff h φ (s • h - x) := by
    have hd := (hφ.differentiable (s • h - x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_sub (s • h))
    rw [diff,diff,hd.fderiv]
    simp
  have ha := hφ.cpt.hasFDerivAt_convolution_right mult H.field.locallyIntegrable
    (hφ.smooth.of_le (by simp)) (s • h)
  have hb := ha.comp_hasDerivAt s ((hasDerivAt_id' s).smul_const h)
  rw [one_smul,convolution_precompR_apply mult H.field.locallyIntegrable
    (hφ.cpt.fderiv ℝ) (hφ.smooth.continuous_fderiv (by simp))] at hb
  change HasDerivAt _ (-(∫ y, ψ y * (h.1*A y+h.2*B y) ∂μ)) s
  rw [← H.direction h ψ hψ]
  simp_rw [he,mul_neg,integral_neg,neg_neg]
  exact hb

/-- Smooth dual translation formula. The mean value parameter is allowed
to depend on the mask and the translation. -/
theorem translate (H : Slope μ f A B) (hφ : Test φ) (h : Pt) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1,
      (∫ y, φ y * (f (y+h)-f y)) =
        -(∫ y, φ (y - s • h) * (h.1*A y+h.2*B y) ∂μ) := by
  let ψ := φ ∘ Neg.neg
  have hψ : Test ψ := ⟨hφ.smooth.comp contDiff_id.neg,
    hφ.cpt.comp_homeomorph (Homeomorph.neg _)⟩
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun x _ => (H.derivative hψ h x).continuousAt.continuousWithinAt)
    (fun x _ => H.derivative hψ h x)
  refine ⟨s,hs,?_⟩
  simp only [ψ,Function.comp_apply,neg_sub,one_smul,zero_smul,sub_zero,div_one,
    mix_eq,zero_sub,neg_neg] at he
  rw [he,← integral_add_right_eq_self (fun y => f y * φ (y-h)) h]
  simp_rw [add_sub_cancel_right,mul_sub,mul_comm (φ _)]
  rw [integral_sub (int_test (H.field.comp_add_right h) hφ) (int_test H.field hφ)]

private theorem scalar_upper {u v a b x y t R : ℝ}
    (h₁ : |u| ≤ R) (h₂ : |v| ≤ R) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hp : 0 ≤ u*a+v*b) :
    -(t*(u*x+v*y)) ≤ R*(|x-a|+|y-b|) := by
  have ha : -(u*(x-a)) ≤ R*|x-a| := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  have hb : -(v*(y-b)) ≤ R*|y-b| := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
  have hn : -(u*x+v*y) ≤ R*(|x-a|+|y-b|) := by linarith
  rw [← mul_neg]
  apply (mul_le_mul_of_nonneg_left hn ht).trans
  exact mul_le_of_le_one_left
    (mul_nonneg ((abs_nonneg u).trans h₁) (add_nonneg (abs_nonneg _) (abs_nonneg _))) hu

private theorem shift_bound [IsFiniteMeasure μ] (H : Slope μ f A B)
    (hφ : Test φ) (h₀ : ∀ x, 0 ≤ φ x) (h₁ : ∀ x, φ x ≤ 1)
    (hc : Function.support φ ⊆ closedBall p (2*r)) (hh : ‖h‖ ≤ 2*r)
    (hp : 0 ≤ h.1*A p + h.2*B p) :
    (∫ y, φ y * (f (y+h)-f y)) ≤ 2*r*((∫ y in closedBall p (4*r), |A y-A p| ∂μ) +
      ∫ y in closedBall p (4*r), |B y-B p| ∂μ) := by
  obtain ⟨s,hs,he⟩ := H.translate hφ h
  let ψ := fun y => φ (y - s • h)
  have ht : Test ψ := ⟨hφ.smooth.comp (contDiff_id.sub contDiff_const),
    hφ.cpt.comp_homeomorph (Homeomorph.subRight (s • h))⟩
  have hm : Integrable (fun y => -(φ (y - s • h) * (h.1*A y+h.2*B y))) μ :=
    (((H.fst.const_mul h.1).add (H.snd.const_mul h.2)).bdd_mul
      ht.smooth.continuous.aestronglyMeasurable
      (ht.cpt.exists_bound_of_continuous ht.smooth.continuous)).neg
  let S := closedBall p (4*r)
  have hS : MeasurableSet S := measurableSet_closedBall
  have ha : Integrable (fun y => |A y-A p|) μ := (H.fst.sub (integrable_const (A p))).abs
  have hb : Integrable (fun y => |B y-B p|) μ := (H.snd.sub (integrable_const (B p))).abs
  rw [he,← integral_neg,← integral_add ha.integrableOn hb.integrableOn,
    ← integral_indicator hS,← integral_const_mul]
  apply integral_mono_ae hm (((ha.add hb).indicator hS).const_mul _)
  filter_upwards with y
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy]
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hh
    exact scalar_upper hh.1 hh.2 (h₀ _) (h₁ _) hp
  have hz : φ (y - s • h) = 0 := by
    by_contra hn
    have hy' := mem_closedBall.mp (hc hn)
    have hv : dist y (y - s • h) ≤ 2*r := by
      rw [dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans hh
    apply hy
    exact mem_closedBall.mpr ((dist_triangle _ _ _).trans
      ((add_le_add hv hy').trans_eq (by ring)))
  rw [hz,zero_mul,neg_zero,Set.indicator_of_notMem hy,mul_zero]

private theorem four_limit :
    Tendsto (fun r => 4*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.const_mul 4,
    hr.mono fun _ h => mul_pos (by norm_num) h⟩

theorem smooth_shift [IsFiniteMeasure μ] (H : Slope μ f A B)
    (ha : Flat μ A p) (hb : Flat μ B p) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ h : Pt, ‖h‖ ≤ 2*r → 0 ≤ h.1*A p+h.2*B p →
      ∀ φ : Pt → ℝ, Test φ → (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) →
      Function.support φ ⊆ closedBall p (2*r) →
      (∫ y, φ y * (f (y+h)-f y)) ≤ δ*r^2 := by
  filter_upwards [four_limit.eventually (ha (δ/16) (by positivity)),
    four_limit.eventually (hb (δ/16) (by positivity)),self_mem_nhdsWithin]
    with r hr hs hu v hv hp ψ ht h₀ h₁ hc
  change 0 < r at hu
  apply (H.shift_bound ht h₀ h₁ hc hv hp).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add hr hs) (by positivity)).trans_eq (by ring)

end Slope
end Chain
end PlanarLJ.Cap.Push
