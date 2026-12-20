import CapSquareTest
import CapRimArea
noncomputable section
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
namespace PlanarLJ.Cap

open Smooth Rim Push.Chain
open scoped ContDiff ComplexConjugate
namespace Square

variable {μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {V : View}
variable {K : Set Pt} {A r δ : ℝ} {φ : Pt → ℝ}

theorem int_close {f g h : Pt → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (hle : ∀ᵐ x ∂μ, |f x-g x| ≤ h x) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ ∫ x, h x ∂μ := by
  rw [← integral_sub hf hg]
  exact (abs_integral_le_integral_abs).trans (integral_mono_ae (hf.sub hg).abs hh hle)

theorem model_indicator (V : View) (x : Pt) :
    solid V.model x = if (V.image x).1 < 0 then 1 else 0 := by
  simp only [solid,View.model]
  split
  · exact unitSixth (by rw [show norm2 V.e = 1 from V.direction]; norm_num)
  simp [norm2,dot,origin]

theorem model_norm (V : View) (x : Pt) : solid V.model x = ‖asComplex (V.model x)‖ := by
  have he : ‖asComplex (V.model x)‖^2 = solid V.model x := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    rfl
  rw [model_indicator] at he ⊢
  by_cases h : (V.image x).1 < 0 <;> simp only [h,if_true,if_false] at he ⊢ <;>
    nlinarith only [he,norm_nonneg (asComplex (V.model x))]

theorem model_pair (V : View) (hφ : Test φ) :
    Integrable (fun x => solid V.model x * φ x) := by
  have hc : Continuous (fun x => (V.image x).1) := by
    simp only [View.image,axes,dot,cross,csub]
    fun_prop
  have hm := (isOpen_lt hc (continuous_const (y:=(0:ℝ)))).measurableSet
  apply (hφ.integrable.indicator hm).congr
  filter_upwards with x
  simp only [model_indicator,Set.indicator,Set.mem_setOf_eq]
  split <;> simp

theorem model_dist (V : View) (hp : Profile K A z) :
    ∀ᵐ x, |solid z x-solid V.model x| ≤ 2*dist (z x) (V.model x) := by
  filter_upwards [solid_norm hp] with x hx
  rw [hx,model_norm]
  apply (abs_norm_sub_norm_le _ _).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply]
  change d2 (z x) (V.model x) ≤ _
  nlinarith only [(d2_sup (z x) (V.model x)).2,sq_nonneg (dist (z x) (V.model x))]

section
variable [IsFiniteMeasure μ]
variable (I : Interface G)

/-- Project the two signed occupation derivatives onto the fixed
normal of the viewing square. -/
def signed (V : View) (x : Pt) :=
  (normal V).1 * I.x.d x + (normal V).2 * I.y.d x

theorem signed_integrable (V : View) : Integrable (signed I V) μ :=
  (I.x.integrable.const_mul _).add (I.y.integrable.const_mul _)

theorem signed_action (V : View) (hz : Integrable (solid z)) :
    Carries μ (normal V) (solid z) (signed I V) := by
  intro φ hφ
  have he (x : Pt) : solid z x * diff (normal V) φ x =
      (normal V).1 * (solid z x * diff e₁ φ x) +
      (normal V).2 * (solid z x * diff e₂ φ x) := by
    have hn : normal V = (normal V).1 • e₁ + (normal V).2 • e₂ := by ext <;> simp [e₁,e₂]
    conv_lhs => rw [hn,diff,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    unfold diff
    ring
  simp_rw [he]
  have h₁ := int_test hz (hφ.partialD e₁)
  have h₂ := int_test hz (hφ.partialD e₂)
  rw [integral_add (h₁.const_mul _) (h₂.const_mul _),integral_const_mul,integral_const_mul,
    I.x.action φ hφ,I.y.action φ hφ,← integral_const_mul,← integral_const_mul]
  have hx : Integrable (fun x => φ x * I.x.d x) μ := by
    simp_rw [mul_comm (φ _)]
    exact int_test I.x.integrable hφ
  have hy : Integrable (fun x => φ x * I.y.d x) μ := by
    simp_rw [mul_comm (φ _)]
    exact int_test I.y.integrable hφ
  rw [← integral_add (hx.const_mul _) (hy.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  unfold signed
  ring

theorem signed_flux (hp : Profile K A z) (hz : Integrable z) (ht : V.Trace z)
    (f : Cutoff) (hf : f.rOut ≤ 1) (hd : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      |(∫ x, window V f r x * signed I V x ∂μ) - r * ∫ t, f t| ≤ δ*r := by
  obtain ⟨C,hC,hb⟩ := diff_bound V f
  have hi := (bounded_parts hp hz).2.2.integrable
  filter_upwards [self_mem_nhdsWithin,ht (δ/(2*C)) (by positivity)] with r hr hl
  change 0 < r at hr
  have hw := window_test V f hr
  have hj := hw.partialD (normal V)
  rw [← signed_action I V hi _ hw,← model_flux V f hr]
  let E := Metric.closedBall V.p (8*r)
  let q := E.indicator (fun x => dist (z x) (V.model x))
  have hq : Integrable q := by
    rw [show q = E.indicator (fun x => ‖z x-V.model x‖) by simp [q,dist_eq_norm]]
    exact (integrable_indicator_iff measurableSet_closedBall).mpr
      ((hz.integrableOn.sub (V.model_integrable r)).norm)
  apply le_trans _ (show (∫ x, (2*C/r)*q x) ≤ δ*r from by
    rw [integral_const_mul,show (∫ x, q x) = V.loss z r from
      integral_indicator measurableSet_closedBall]
    exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*C/r)).trans_eq (by field_simp))
  apply int_close (int_test hi hj) (model_pair V hj) (hq.const_mul _)
  filter_upwards [model_dist V hp] with x hx
  rw [← sub_mul,abs_mul]
  by_cases he : x ∈ E
  · have he' : q x = dist (z x) (V.model x) := Set.indicator_of_mem he _
    rw [he']
    exact (mul_le_mul hx (hb r hr x) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h : 2*r < dist x V.p := by
    rw [show E = _ from rfl,Metric.mem_closedBall] at he
    linarith only [hr,he]
  rw [outside_diff f hf hr h,abs_zero,mul_zero]
  exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => dist_nonneg) _)

end

end Square

end PlanarLJ.Cap
