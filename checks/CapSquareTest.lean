import CapRimView
import CapTraceScale
import CapFlatTest
import CapPushSurface
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
noncomputable section
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
namespace PlanarLJ.Cap

open Smooth Rim Push.Chain
open scoped ContDiff ComplexConjugate
namespace Square

variable {n x : Pt} {V : View} {r : ℝ}
abbrev Cutoff := ContDiffBump (0:ℝ)

theorem axes_integral (hn : unit n) (f : Pt → ℝ) :
    (∫ x, f (axes n x)) = ∫ x, f x := by
  let w := conj (asComplex n)
  have hw : ‖w‖ = 1 := by
    have he : ‖asComplex n‖^2 = 1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      exact hn
    rw [show w = _ from rfl,Complex.norm_conj]
    nlinarith only [he,norm_nonneg (asComplex n)]
  have h₀ : w ≠ 0 := by intro h; simp [h] at hw
  let U : ℂˣ := Units.mk0 w h₀
  let L : ℂ ≃ₗᵢ[ℝ] ℂ :=
    ⟨(LinearEquiv.smulOfUnit (M:=ℂ) U).restrictScalars ℝ,fun z => by
      change ‖w*z‖ = ‖z‖
      rw [norm_mul,hw,one_mul]⟩
  have hm := Complex.volume_preserving_equiv_real_prod
  have he (z : ℂ) : axes n (Complex.measurableEquivRealProd z) =
      Complex.measurableEquivRealProd (L z) := by
    change axes n (z.re,z.im) = ((w*z).re,(w*z).im)
    ext <;> simp [w,asComplex,axes,dot,cross] <;> ring
  rw [← hm.integral_comp Complex.measurableEquivRealProd.measurableEmbedding
    (fun x => f (axes n x)),← hm.integral_comp Complex.measurableEquivRealProd.measurableEmbedding f]
  simp_rw [he]
  exact L.measurePreserving.integral_comp L.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z => f (Complex.measurableEquivRealProd z))

def half (n x : Pt) : ℝ := if dot x n < 0 then 1 else 0

def product (n : Pt) (f : Cutoff) (x : Pt) := f (dot x n)*f (cross n x)

theorem axes_norm (hn : unit n) (x : Pt) : ‖x‖ ≤ 2*‖axes n x‖ := by
  have h := (d2_sup (axes n x) (axes n 0)).2
  rw [axes_d2 hn,show axes n 0 = 0 by ext <;> simp [axes,dot,cross],dist_zero_right] at h
  rw [← dist_zero_right]
  apply dist_of_d2 (by positivity)
  nlinarith only [h,sq_nonneg ‖axes n x‖]

theorem product_one (f : Cutoff) (h : ‖axes n x‖ ≤ f.rIn) : product n f x = 1 := by
  rw [← dist_zero_right,Prod.dist_eq,max_le_iff] at h
  change f (axes n x).1 * f (axes n x).2 = 1
  rw [f.one_of_mem_closedBall (Metric.mem_closedBall.mpr h.1),
    f.one_of_mem_closedBall (Metric.mem_closedBall.mpr h.2),one_mul]

theorem product_zero (f : Cutoff) (h : f.rOut ≤ ‖axes n x‖) : product n f x = 0 := by
  rw [← dist_zero_right,Prod.dist_eq,le_max_iff] at h
  rcases h with h|h
  · exact mul_eq_zero_of_left (f.zero_of_le_dist h) _
  exact mul_eq_zero_of_right _ (f.zero_of_le_dist h)

theorem product_test (hn : unit n) (f : Cutoff) : Test (product n f) := by
  constructor
  · apply ContDiff.mul
    · exact f.contDiff.comp (show ContDiff ℝ ∞ (fun x : Pt => dot x n) by unfold dot; fun_prop)
    exact f.contDiff.comp (show ContDiff ℝ ∞ (fun x : Pt => cross n x) by unfold cross; fun_prop)
  apply exists_compact_iff_hasCompactSupport.mp
  refine ⟨_,isCompact_closedBall 0 (2*f.rOut),?_⟩
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  exact product_zero f (by linarith only [hx,axes_norm hn x])

theorem product_diff (hn : unit n) (f : Cutoff) (x : Pt) :
    diff n (product n f) x = deriv f (dot x n) * f (cross n x) := by
  rw [diff,← ((product_test hn f).differentiable x).lineDeriv_eq_fderiv,lineDeriv]
  have he (t : ℝ) : product n f (x+t • n) = f (dot x n+t)*f (cross n x) := by
    have hd : dot (x+t • n) n = dot x n+t := by
      unfold unit norm2 dot at hn
      simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      linear_combination t*hn
    have hc : cross n (x+t • n) = cross n x := by
      simp only [cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [product,hd,hc]
  simp_rw [he]
  rw [deriv_mul_const,deriv_comp_const_add,add_zero]
  exact (((f.contDiff : ContDiff ℝ ∞ f).differentiable (by simp)) (dot x n+0)).comp 0
    (differentiableAt_const _ |>.add differentiableAt_id)

theorem product_mass (hn : unit n) (f : Cutoff) :
    (∫ x, half n x * diff n (product n f) x) = ∫ t, f t := by
  let g := (Set.Iio (0:ℝ)).indicator (deriv f)
  have hg : (∫ t, g t) = 1 := by
    rw [show g = _ from rfl,integral_indicator measurableSet_Iio,
      Measure.restrict_congr_set Iio_ae_eq_Iic,HasCompactSupport.integral_Iic_deriv_eq
        f.contDiff f.hasCompactSupport]
    exact f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
  have he (x : Pt) : half n x * diff n (product n f) x =
      g (axes n x).1 * f (axes n x).2 := by
    simp only [product_diff hn,half,g,Set.indicator,Set.mem_Iio,axes]
    split <;> simp
  simp_rw [he]
  rw [axes_integral hn (fun x => g x.1*f x.2)]
  change (∫ x : Pt, g x.1*f x.2 ∂volume.prod volume) = _
  rw [integral_prod_mul,hg,one_mul]


theorem mass_bounds (f : Cutoff) :
    2*f.rIn ≤ (∫ t, f t) ∧ (∫ t, f t) ≤ 2*f.rOut := by
  have hi : Integrable (⇑f) :=
    (f.contDiff : ContDiff ℝ ∞ f).continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have h (a : ℝ) : Integrable ((Metric.closedBall 0 a).indicator (fun _ : ℝ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have he (a : ℝ) (ha : 0 ≤ a) :
      (∫ t : ℝ, (Metric.closedBall 0 a).indicator (fun _ => (1:ℝ)) t) = 2*a := by
    rw [integral_indicator_const _ measurableSet_closedBall,Real.closedBall_eq_Icc,
      Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
    ring
  rw [← he _ f.rIn_pos.le,← he _ (f.rIn_pos.trans f.rIn_lt_rOut).le]
  constructor
  · apply integral_mono (h _) hi
    intro t
    by_cases ht : t ∈ Metric.closedBall 0 f.rIn
    · rw [Set.indicator_of_mem ht,f.one_of_mem_closedBall ht]
    rw [Set.indicator_of_notMem ht]
    exact f.nonneg
  apply integral_mono hi (h _)
  intro t
  by_cases ht : t ∈ Metric.closedBall 0 f.rOut
  · rw [Set.indicator_of_mem ht]
    exact f.le_one
  rw [Set.indicator_of_notMem ht,f.zero_of_le_dist
    (le_of_lt (lt_of_not_ge (fun h => ht (Metric.mem_closedBall.mpr h))))]

def normal (V : View) := rot V.e V.ν

theorem normal_unit (V : View) : unit (normal V) := by
  rw [unit,normal,normRot,show norm2 V.e = 1 from V.direction,one_mul]
  exact V.normal

theorem image_eq (V : View) (x : Pt) : V.image x = axes (normal V) (x-V.p) := by
  ext <;> simp [View.image,normal,axes,dot,cross,rot,csub] <;> ring

theorem scale_axes (V : View) (x : Pt) (hr : 0 < r) :
    ‖axes (normal V) (r⁻¹ • (x-V.p))‖ = V.radial x / r := by
  rw [View.radial,image_eq]
  change ‖axes _ (scale _ _)‖ = _
  rw [axes_scale]
  change ‖r⁻¹ • axes (normal V) (x-V.p)‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul]

def window (V : View) (f : Cutoff) (r : ℝ) := rescale V.p r (product (normal V) f)

theorem window_test (V : View) (f : Cutoff) (hr : 0 < r) : Test (window V f r) :=
  rescale_test (product_test (normal_unit V) f) _ hr

theorem window_range (V : View) (f : Cutoff) (r : ℝ) (x : Pt) :
    0 ≤ window V f r x ∧ window V f r x ≤ 1 :=
  ⟨mul_nonneg f.nonneg f.nonneg,mul_le_one₀ f.le_one f.nonneg f.le_one⟩

theorem window_one (f : Cutoff) (hr : 0 < r) (h : V.radial x ≤ f.rIn*r) :
    window V f r x = 1 :=
  product_one f (by rw [scale_axes V x hr]; exact (div_le_iff₀ hr).mpr h)

theorem window_zero (f : Cutoff) (hr : 0 < r) (h : f.rOut*r ≤ V.radial x) :
    window V f r x = 0 :=
  product_zero f (by rw [scale_axes V x hr]; exact (le_div_iff₀ hr).mpr h)

theorem outside (f : Cutoff) (hf : f.rOut ≤ 1) (hr : 0 < r) (h : 2*r < dist x V.p) :
    window V f r x = 0 := by
  apply window_zero f hr
  linarith only [h,V.dist_center x,mul_le_mul_of_nonneg_right hf hr.le]

theorem outside_diff (f : Cutoff) (hf : f.rOut ≤ 1) (hr : 0 < r) (h : 2*r < dist x V.p) :
    diff (normal V) (window V f r) x = 0 := by
  have he : window V f r =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds h)] with y hy
    exact outside f hf hr hy
  rw [diff,he.fderiv_eq]
  simp

theorem diff_bound (V : View) (f : Cutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ x, |diff (normal V) (window V f r) x| ≤ C/r := by
  have ht := (product_test (normal_unit V) f).partialD (normal V)
  obtain ⟨C,hC⟩ := ht.cpt.exists_bound_of_continuous ht.smooth.continuous
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro r hr x
  rw [window,rescale_diff (product_test (normal_unit V) f),abs_mul,
    abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hr).le
  rw [← Real.norm_eq_abs]
  exact (hC _).trans (le_max_left _ _)

theorem half_eq (V : View) (hr : 0 < r) (x : Pt) :
    solid V.model x = rescale V.p r (half (normal V)) x := by
  have hs : dot (r⁻¹ • (x-V.p)) (normal V) = r⁻¹ * (V.image x).1 := by
    rw [image_eq]
    simp only [axes,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have he : r⁻¹ * (V.image x).1 < 0 ↔ (V.image x).1 < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_of_pos_left (inv_pos.mpr hr) :
      r⁻¹ * (V.image x).1 < r⁻¹ * 0 ↔ (V.image x).1 < 0)
  simp only [rescale,half,hs,he,solid,View.model]
  split
  · exact unitSixth (by rw [show norm2 V.e = 1 from V.direction]; norm_num)
  simp [norm2,dot,origin]

theorem model_flux (V : View) (f : Cutoff) (hr : 0 < r) :
    (∫ y, solid V.model y * diff (normal V) (window V f r) y) = r * ∫ t, f t := by
  have he (y : Pt) : solid V.model y * diff (normal V) (window V f r) y =
      r⁻¹ * rescale V.p r (fun x => half (normal V) x * diff (normal V)
        (product (normal V) f) x) y := by
    rw [half_eq V hr,window,rescale_diff (product_test (normal_unit V) f)]
    unfold rescale
    ring
  simp_rw [he]
  rw [integral_const_mul,rescale_integral _ _ hr,product_mass (normal_unit V)]
  field_simp

end Square

end PlanarLJ.Cap
