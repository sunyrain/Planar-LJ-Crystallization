import CapCalStep
import CapCalShift
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

variable {B : Bulk ℝ} {S : Surface ℝ} {F : Pt → Pt → Pt} {κ : ℝ}
  {q v : Pt} {φ : Pt → ℝ} {μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {I : Interface G}

def dotMap (v : Pt) : Pt →L[ℝ] ℝ :=
  v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

def probe (F : Pt → Pt → Pt) (φ : Pt → ℝ) (v q x : Pt) := φ x * coord F v q x

def rate (F : Pt → Pt → Pt) (φ : Pt → ℝ) (v q x : Pt) :=
  diff v φ x * coord F v q x + φ x * dot v (fderiv ℝ (F q) x v)

def quotient (F : Pt → Pt → Pt) (φ : Pt → ℝ) (v : Pt) (z : Pt → Pt) (n : ℕ) (x : Pt) :=
  (probe F φ v (z x) (x+Smooth.step n • v)-probe F φ v (z x) x)/Smooth.step n

namespace Family

theorem origin_zero (H : Family S.c κ F) : F origin = fun _ => (0:Pt) :=
  funext H.zero

theorem probe_zero (H : Family S.c κ F) (φ : Pt → ℝ) (v x : Pt) :
    probe F φ v origin x = 0 := by
  rw [probe,coord,H.zero]
  simp [dot,origin]

theorem probe_deriv (H : Family S.c κ F) (hφ : Test φ) (hq : q = origin ∨ unit q)
    (v x : Pt) (s : ℝ) :
    HasDerivAt (fun t : ℝ => probe F φ v q (x+t • v)) (rate F φ v q (x+s • v)) s := by
  have hq' : Differentiable ℝ (F q) := by
    rcases hq with rfl|hq
    · rw [H.origin_zero]
      exact differentiable_const _
    exact (H.smooth _ hq).differentiable le_rfl
  have ha : HasDerivAt (fun t : ℝ => x+t • v) v s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x
  have h₁ := (hφ.differentiable (x+s • v)).hasFDerivAt.comp_hasDerivAt s ha
  have h₂ := (hq' (x+s • v)).hasFDerivAt.comp_hasDerivAt s ha
  have h₃ := (dotMap v).hasFDerivAt.comp_hasDerivAt s h₂
  exact h₁.mul h₃

theorem quotient_tendsto (H : Family S.c κ F) (hφ : Test φ) (hq : z q = origin ∨ unit (z q))
    (v : Pt) : Tendsto (fun n => quotient F φ v z n q) atTop (𝓝 (rate F φ v (z q) q)) := by
  have ht : Tendsto Smooth.step atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨step_zero,Eventually.of_forall step_pos⟩
  have hd := (H.probe_deriv hφ hq v q 0).tendsto_slope_zero_right.comp ht
  simpa only [Function.comp_apply,zero_add,zero_smul,add_zero,smul_eq_mul,quotient,
    div_eq_inv_mul] using hd

theorem probe_measurable (H : Family S.c κ F) (hφ : Test φ) (hz : Integrable z)
    (v h : Pt) :
    AEStronglyMeasurable (fun x => probe F φ v (z x) (x+h)) volume := by
  have hm := (measurable_id.add_const h)
  have hu := H.measurable.comp_aemeasurable (hz.aemeasurable.prodMk hm.aemeasurable)
  have ha := hφ.smooth.continuous.measurable.comp hm
  exact (ha.aemeasurable.mul ((dotMap v).continuous.measurable.comp_aemeasurable hu)).aestronglyMeasurable

theorem quotient_measurable (H : Family S.c κ F) (hφ : Test φ) (hz : Integrable z)
    (v : Pt) (n : ℕ) : AEStronglyMeasurable (quotient F φ v z n) volume := by
  have ht := H.probe_measurable hφ hz v 0
  simp only [add_zero] at ht
  exact (((H.probe_measurable hφ hz v _).sub ht).aemeasurable.div_const _).aestronglyMeasurable

private theorem rate_bound (H : Family S.c κ F) (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hφ : Test φ) (hv : unit v) :
    ∃ C : ℝ, ∀ q, unit q → ∀ x, |rate F φ v q x| ≤ C := by
  obtain ⟨P,hP⟩ := hφ.cpt.exists_bound_of_continuous hφ.smooth.continuous
  obtain ⟨D,hD⟩ := (hφ.partialD v).cpt.exists_bound_of_continuous
    (hφ.partialD v).smooth.continuous
  obtain ⟨L,hL⟩ := H.bound _ hφ.cpt.isCompact
  refine ⟨D*2 + |P| * (‖dotMap v‖ * (|L| * ‖v‖)),fun q hq x => ?_⟩
  unfold rate
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,← Real.norm_eq_abs (diff v φ x),← Real.norm_eq_abs (φ x)]
  apply add_le_add (mul_le_mul (hD x) (H.coord_bound hb hs (Or.inr hq) hv x)
    (abs_nonneg _) ((norm_nonneg _).trans (hD x)))
  by_cases hh : φ x = 0
  · rw [hh,norm_zero,zero_mul]
    positivity
  apply mul_le_mul ((hP x).trans (le_abs_self _)) _ (abs_nonneg _) (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  apply ((dotMap v).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact ((fderiv ℝ (F q) x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((hL q hq x (subset_tsupport φ hh)).trans (le_abs_self _)) (norm_nonneg _))

/-- No joint differentiability in (q,x) is used. Finite differences are
jointly measurable, and their support stays in the support of z. -/
theorem directional_limit (H : Family S.c κ F) (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hz : Continuum.Field B I) (hφ : Test φ) (hv : unit v) :
    Integrable (fun x => rate F φ v (z x) x) ∧
    (∀ n, Integrable (quotient F φ v z n)) ∧
    Tendsto (fun n => ∫ x, quotient F φ v z n x) atTop (𝓝 (∫ x, rate F φ v (z x) x)) := by
  obtain ⟨K,C,hk,hp⟩ := hz.bounded
  obtain ⟨L,hL⟩ := H.rate_bound hb hs hφ hv
  let g := K.indicator fun _ => |L|
  have hi : Integrable g :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  have hm := H.quotient_measurable hφ hz.integrable v
  have hl : ∀ᵐ x, Tendsto (fun n => quotient F φ v z n x) atTop (𝓝 (rate F φ v (z x) x)) :=
    hp.values.mono fun _ hx => H.quotient_tendsto hφ hx.1 _
  have hq (n : ℕ) : ∀ᵐ x, ‖quotient F φ v z n x‖ ≤ g x := by
    filter_upwards [hp.values] with x hx
    rcases hx.1 with he|hu
    · rw [quotient,he,H.probe_zero,H.probe_zero,sub_zero,zero_div,norm_zero]
      exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
    have hx' : x ∈ K := of_not_not fun hn => by
      have hh : norm2 (z x) = 1 := hu
      rw [hx.2 hn] at hh
      norm_num [origin,norm2,dot] at hh
    obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope _ _ (step_pos n)
      (fun s _ => (H.probe_deriv hφ (Or.inr hu) v x s).continuousAt.continuousWithinAt)
      (fun s _ => H.probe_deriv hφ (Or.inr hu) v x s)
    simp only [zero_smul,add_zero,sub_zero] at ht
    rw [quotient,← ht,Real.norm_eq_abs,show g x = |L| from Set.indicator_of_mem hx' _]
    exact (hL _ hu _).trans (le_abs_self _)
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hl) ?_,
    fun n => hi.mono' (hm n) (hq n),
    tendsto_integral_of_dominated_convergence g hm hi hq hl⟩
  filter_upwards [hl,ae_all_iff.mpr hq] with x hx hh
  exact le_of_tendsto' hx.norm hh

end Family

end PlanarLJ.Cap.Calibration
