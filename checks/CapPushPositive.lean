import CapPushShift
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

open Metric
open Classical

variable {μ : Measure Pt} {f g A B : Pt → ℝ} {h p : Pt} {r d δ : ℝ}

private theorem mask_bound (hr : 0 < r) (hi : Integrable f)
    (hu : ∀ φ : Pt → ℝ, Test φ → (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) →
      Function.support φ ⊆ closedBall p (2*r) → (∫ y, φ y * f y) ≤ d) :
    (∫ y in closedBall p r, max (f y) 0) ≤ d := by
  let g := hi.aestronglyMeasurable.mk f
  have hg : Measurable g := hi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let E := closedBall p r ∩ {y | 0 < g y}
  have he : MeasurableSet E := measurableSet_closedBall.inter (measurableSet_lt measurable_const hg)
  let u := E.indicator fun _ => (1:ℝ)
  have hu₀ (x : Pt) : u x = 0 ∨ u x = 1 := by
    by_cases hx : x ∈ E
    · exact Or.inr (Set.indicator_of_mem hx _)
    exact Or.inl (Set.indicator_of_notMem hx _)
  have hc : Function.support u ⊆ closedBall p r := fun x hx => by
    by_contra hn
    exact hx (Set.indicator_of_notMem (fun h => hn h.1 : x ∉ E) _)
  have hb : Bounded u := by
    refine ⟨(integrable_indicator_iff he).mpr (integrableOn_const ?_),?_⟩
    · exact ((measure_mono Set.inter_subset_left).trans_lt
        (isCompact_closedBall p r).measure_lt_top).ne
    filter_upwards with x
    rcases hu₀ x with hx|hx <;> simp [hx]
  have ht := hb.test_limit hi
  have heq : (∫ y in closedBall p r, max (f y) 0) = ∫ y, u y * f y := by
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards [hi.aestronglyMeasurable.ae_eq_mk] with y hy
    change f y = g y at hy
    by_cases hf : y ∈ closedBall p r
    · rw [Set.indicator_of_mem hf]
      by_cases hp : 0 < g y
      · rw [hy,max_eq_left hp.le,show u y = 1 by simp [u,E,hf,hp],one_mul]
      rw [hy,max_eq_right (le_of_not_gt hp),show u y = 0 by simp [u,E,hf,hp],zero_mul]
    rw [Set.indicator_of_notMem hf,show u y = 0 by simp [u,E,hf],zero_mul]
  rw [heq]
  apply le_of_tendsto ht
  filter_upwards [step_zero.eventually (gt_mem_nhds hr)] with j hj
  apply hu _ (avg_test hb.integrable
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p r) hc) j)
  · intro x
    rw [avg,mix_eq]
    apply integral_nonneg
    intro y
    exact mul_nonneg ((hu₀ y).elim (fun h => h.ge) (fun h => zero_le_one.trans_eq h.symm))
      ((disc j).nonneg_normed _)
  · exact fun x => (le_abs_self _).trans (avg_bound hb.unit j x)
  intro x hx
  by_contra hn
  have hz : u x = 0 := of_not_not fun h =>
    hn (closedBall_subset_closedBall (by linarith : r ≤ 2*r) (hc h))
  apply hx
  apply Eq.trans _ hz
  apply avg_constant
  intro y hy
  rw [hz]
  by_contra hh
  have h₁ := mem_closedBall.mp (hc hh)
  have h₂ := (mem_ball'.mp hy).trans hj
  exact hn (mem_closedBall.mpr ((dist_triangle x y p).trans (by linarith)))

theorem Slope.one_sided [IsFiniteMeasure μ] (H : Slope μ f A B)
    (ha : Flat μ A p) (hb : Flat μ B p) (hd : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ h : Pt, ‖h‖ ≤ 2*r → 0 ≤ h.1*A p+h.2*B p →
      (∫ y in closedBall p r, max (f (y+h)-f y) 0) ≤ δ*r^2 := by
  filter_upwards [H.smooth_shift ha hb hd,self_mem_nhdsWithin] with r hr hu v hv hp
  exact mask_bound hu ((H.field.comp_add_right v).sub H.field) (hr v hv hp)

theorem Carries.neg {v : Pt} (h : Carries μ v f A) : Carries μ v (-f) (-A) := by
  intro φ hφ
  simp_rw [Pi.neg_apply,mul_neg,neg_mul,integral_neg,h φ hφ]

theorem Slope.neg (H : Slope μ f A B) : Slope μ (-f) (-A) (-B) :=
  ⟨H.field.neg,H.fst.neg,H.snd.neg,H.along₁.neg,H.along₂.neg⟩

theorem Flat.neg (h : Flat μ f p) : Flat μ (-f) p := by
  simpa only [Flat,Pi.neg_apply,neg_sub_neg,abs_sub_comm (f p)] using h

theorem pos_integrable (hf : Integrable f) (h : Pt) :
    Integrable (fun y => max (f (y+h)-f y) 0) :=
  ((hf.comp_add_right h).sub hf).sup (integrable_zero _ _ _)

theorem Slope.two_sided [IsFiniteMeasure μ] (H : Slope μ f A B)
    (ha : Flat μ A p) (hb : Flat μ B p) (hz : A p = 0) (hw : B p = 0) (hd : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ h : Pt, ‖h‖ ≤ 2*r →
      (∫ y in closedBall p r, |f (y+h)-f y|) ≤ δ*r^2 := by
  filter_upwards [H.one_sided ha hb (half_pos hd),
    H.neg.one_sided ha.neg hb.neg (half_pos hd)] with r hr hu v hv
  have h₁ := hr v hv (by simp [hz,hw])
  have h₂ := hu v hv (by simp [hz,hw])
  have he (y : Pt) : |f (y+v)-f y| = max (f (y+v)-f y) 0 +
      max ((-f) (y+v)-(-f) y) 0 := by
    simp only [Pi.neg_apply,neg_sub_neg]
    rcases le_total (f (y+v)) (f y) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr h),
        max_eq_left (sub_nonneg.mpr h),neg_sub,zero_add]
    rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr h),
      max_eq_right (sub_nonpos.mpr h),add_zero]
  simp_rw [he]
  rw [integral_add (pos_integrable H.field v).integrableOn
    (pos_integrable H.neg.field v).integrableOn]
  exact (add_le_add h₁ h₂).trans_eq (by ring)
end Chain
end PlanarLJ.Cap.Push
