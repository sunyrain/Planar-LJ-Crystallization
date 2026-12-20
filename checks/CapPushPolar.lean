import Mathlib.MeasureTheory.Function.ContinuousMapDense
import CapPushVanish
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

/-- The prescribed candidate polar is unit almost everywhere for the
finite candidate measure. There is no assertion about any discrete
probes in this definition. -/
structure Polar (V : Measure Pt) (p : Pt → ℂ) : Prop where
  measurable : AEStronglyMeasurable p V
  unit : ∀ᵐ x ∂V, ‖p x‖ = 1

variable {V : Measure Pt} [IsFiniteMeasure V] {p : Pt → ℂ}

theorem Polar.integrable (hp : Polar V p) : Integrable p V := by
  apply (integrable_const (μ := V) (1:ℝ)).mono' hp.measurable
  filter_upwards [hp.unit] with x hx
  exact hx.le

theorem Polar.pair_integrable (hp : Polar V p) {F : Pt → ℂ} (hf : Continuous F)
    (hk : HasCompactSupport F) : Integrable (fun x => testPair (F x) (p x)) V := by
  have hc : Continuous (fun z : ℂ × ℂ => testPair z.1 z.2) := by
    unfold testPair
    fun_prop
  apply (hf.integrable_of_hasCompactSupport (μ := V) hk).norm.mono'
    (hc.comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hp.measurable))
  filter_upwards [hp.unit] with x hx
  rw [Real.norm_eq_abs]
  exact (pair_le _ _).trans_eq (by rw [hx,mul_one])

theorem cut_continuous (χ : Cut) : Continuous χ.f := by
  have hl : LipschitzWith ⟨χ.L,χ.nonneg⟩ χ.f :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [Real.dist_eq]; exact χ.lip x y
  exact hl.continuous

theorem weight_continuous (χ : Cut) {F : Pt → ℂ} (hf : Continuous F) :
    Continuous (weightTest χ F) := by
  unfold weightTest
  exact ((Complex.continuous_ofReal.comp (cut_continuous χ)).pow 2).mul hf

theorem weight_compact (χ : Cut) {F : Pt → ℂ} (hk : HasCompactSupport F) :
    HasCompactSupport (weightTest χ F) :=
  HasCompactSupport.mul_left (f := fun x => (χ.f x:ℂ)^2) hk

private def clip (z : ℂ) := z/(max 1 ‖z‖ : ℝ)

private theorem clip_continuous : Continuous clip := by
  apply continuous_id.div (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm))
  intro x
  exact Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'

private theorem clip_norm (z : ℂ) : ‖clip z‖ ≤ 1 := by
  have hp : 0 < max 1 ‖z‖ := zero_lt_one.trans_le (le_max_left _ _)
  rw [clip,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  exact le_max_right _ _

private theorem clip_close {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    ‖u-clip z‖ ≤ 2*‖u-z‖ := by
  have hz : ‖z-clip z‖ ≤ ‖u-z‖ := by
    rcases le_total ‖z‖ 1 with hl|hl
    · simp [clip,max_eq_left hl]
    have h0 : (‖z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hl).ne'
    have he : z-clip z = ((‖z‖:ℂ)-1)*clip z := by
      rw [clip,max_eq_right hl]
      field_simp
    rw [he,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl)]
    have h := (mul_le_mul_of_nonneg_left (clip_norm z) (sub_nonneg.mpr hl))
    linarith only [h,norm_sub_norm_le z u,hu,norm_sub_rev z u]
  have h := dist_triangle u z (clip z)
  simp only [dist_eq_norm] at h
  linarith only [h,hz]

private theorem test_estimate (χ : Cut) (x : Pt) {u : ℂ} (hu : ‖u‖ = 1) (g : Pt → ℂ) :
    χ.f x ^ 2 ≤ testPair (weightTest χ (clip ∘ g) x) u + 2*‖u-g x‖ := by
  have hs : testPair u u = 1 := by
    rw [show testPair u u = Complex.normSq u by rfl,Complex.normSq_eq_norm_sq,hu,one_pow]
  have hd := (le_abs_self _).trans (pair_le (u-clip (g x)) u)
  rw [hu,mul_one] at hd
  have ht := mul_le_mul_of_nonneg_left (hd.trans (clip_close hu (g x))) (sq_nonneg (χ.f x))
  have hw : χ.f x^2 ≤ 1 := by nlinarith only [(χ.range x).1,(χ.range x).2]
  simp only [testPair,Complex.sub_re,Complex.sub_im] at ht hs
  simp only [weightTest,Function.comp_apply,← Complex.ofReal_pow,testPair,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  linarith only [ht,congrArg (fun y : ℝ => χ.f x^2*y) hs,
    mul_le_mul_of_nonneg_right hw (norm_nonneg (u-g x))]

/-- Approximating a measurable polar by compact continuous unit tests
is valid for an arbitrary finite measure, including singular ones. -/
theorem Polar.probe (hp : Polar V p) (χ : Cut) {r : ℝ}
    (hr : r < ∫ x, (χ.f x)^2 ∂V) :
    ∃ F : Pt → ℂ, Continuous F ∧ HasCompactSupport F ∧ (∀ x, ‖F x‖ ≤ 1) ∧
      r ≤ ∫ x, testPair (weightTest χ F x) (p x) ∂V := by
  let δ := ((∫ x, (χ.f x)^2 ∂V)-r)/2
  have hd : 0 < δ := by unfold δ; linarith only [hr]
  obtain ⟨g,hk,he,hg,hi⟩ := hp.integrable.exists_hasCompactSupport_integral_sub_le hd
  have hc := clip_continuous.comp hg
  have ha := hk.comp_left (show clip 0 = 0 by simp [clip])
  refine ⟨clip ∘ g,hc,ha,fun x => clip_norm (g x),?_⟩
  have hχ : Integrable (fun z => (χ.f z)^2) V := by
    apply (integrable_const (μ := V) (1:ℝ)).mono' ((cut_continuous χ).pow 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith only [(χ.range x).1,(χ.range x).2]
  have ht := hp.pair_integrable (weight_continuous χ hc) (weight_compact χ ha)
  have hdif := (hp.integrable.sub hi).norm.const_mul 2
  have hsum := integral_mono_ae hχ (ht.add hdif) (by
    filter_upwards [hp.unit] with x hx
    exact test_estimate χ x hx g)
  simp only [Pi.add_apply] at hsum
  rw [integral_add ht hdif,integral_const_mul] at hsum
  simp only [Pi.sub_apply] at hsum
  unfold δ at he
  linarith only [hsum,he]

end PlanarLJ.Cap.Push
