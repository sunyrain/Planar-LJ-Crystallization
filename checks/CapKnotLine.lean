import CapKnotBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Knothe
open Smooth Quant Slice

variable {f φ d : ℝ → ℝ} {w : Pt → ℝ}

/-- Fubini gives the distributional derivative without any pointwise
regularity of the density. -/
theorem cum_parts (hf : Integrable f) (hi : Integrable d)
    (hd : ∀ x, HasDerivAt φ (d x) x) (ht : Tendsto φ atTop (𝓝 0)) :
    (∫ x, d x * cum f x) = -∫ x, φ x * f x := by
  let U := {z : Pt | z.2 ≤ z.1}
  let h (x y : ℝ) := U.indicator (fun z => d z.1 * f z.2) (x,y)
  have hh : Integrable (Function.uncurry h) (volume.prod volume) :=
    (hi.mul_prod hf).indicator (measurableSet_le measurable_snd measurable_fst)
  have hl (x : ℝ) : d x * cum f x = ∫ y, h x y := by
    rw [cum,← integral_const_mul,← integral_indicator measurableSet_Iic]
    rfl
  have hr (y : ℝ) : (∫ x, h x y) = -(φ y*f y) := by
    change (∫ x, (Set.Ici y).indicator (fun t => d t * f y) x) = _
    rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
      integral_mul_const,integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun t _ => hd t) hi.integrableOn ht,zero_sub,neg_mul]
  simp_rw [hl,integral_integral_swap hh,hr,integral_neg]

theorem line_parts {F : ℝ → ℝ} {c : ℝ} (hf : Integrable f)
    (hF : ∀ x, F x = c + cum f x) (hh : HasCompactSupport φ) (hi : Integrable d)
    (hd : ∀ x, HasDerivAt φ (d x) x) :
    (∫ x, d x * F x) = -∫ x, φ x * f x := by
  have ht := hh.is_zero_at_infty.mono_left atTop_le_cocompact
  have hb := hh.is_zero_at_infty.mono_left atBot_le_cocompact
  have hz : (∫ x, d x) = 0 := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b:=0) hi.integrableOn hi.integrableOn,
      integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hi.integrableOn hb,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hi.integrableOn ht]
    ring
  have hu : Integrable (fun x => d x * cum f x) := by
    simp_rw [mul_comm (d _)]
    apply hi.bdd_mul (cum_continuous hf).aestronglyMeasurable
    exact ⟨∫ x, ‖f x‖,fun _ => norm_integral_le_integral_norm _ |>.trans
      (setIntegral_le_integral hf.norm (Eventually.of_forall (fun _ => norm_nonneg _)))⟩
  simp_rw [hF,mul_add]
  rw [integral_add (hi.mul_const _) hu,integral_mul_const,hz,zero_mul,zero_add,
    cum_parts hf hi hd ht]

theorem h_cpt (hw : HasCompactSupport w) (y : ℝ) :
    HasCompactSupport (fun x => w (x,y)) :=
  HasCompactSupport.of_support_subset_isCompact (hw.isCompact.image continuous_fst)
    fun x hx => ⟨(x,y),subset_tsupport _ hx,rfl⟩

theorem v_cpt (hw : HasCompactSupport w) (x : ℝ) :
    HasCompactSupport (fun y => w (x,y)) :=
  HasCompactSupport.of_support_subset_isCompact (hw.isCompact.image continuous_snd)
    fun y hy => ⟨(x,y),subset_tsupport _ hy,rfl⟩


theorem h_deriv (hw : Test w) (y x : ℝ) :
    HasDerivAt (fun t => w (t,y)) (diff e₁ w (x,y)) x :=
  (hw.differentiable _).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))

theorem v_deriv (hw : Test w) (x y : ℝ) :
    HasDerivAt (fun t => w (x,t)) (diff e₂ w (x,y)) y :=
  (hw.differentiable _).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))

theorem h_integrable (hw : Test w) (y : ℝ) : Integrable (fun x => w (x,y)) :=
  (hw.smooth.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
    (h_cpt hw.cpt y)

theorem v_integrable (hw : Test w) (x : ℝ) : Integrable (fun y => w (x,y)) :=
  (hw.smooth.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (v_cpt hw.cpt x)

end PlanarLJ.Cap.Knothe
