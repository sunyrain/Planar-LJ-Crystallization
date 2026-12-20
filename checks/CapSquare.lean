import CapSquareFlux
noncomputable section
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
namespace PlanarLJ.Cap

open Smooth Rim Push.Chain
open scoped ContDiff ComplexConjugate
namespace Square

variable {μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {V : View}
variable {K : Set Pt} {A r δ : ℝ} {φ : Pt → ℝ}

variable (I : Interface G)

def weight (x : Pt) := √(I.x.d x ^ 2 + I.y.d x ^ 2)

theorem weight_measurable : Measurable (weight I) := by
  have hx := I.x.measurable
  have hy := I.y.measurable
  unfold weight
  fun_prop

theorem weight_nonneg (x : Pt) : 0 ≤ weight I x := Real.sqrt_nonneg _

theorem norm_bound (u v : ℝ) : ‖asComplex (u,v)‖ ≤ |u|+|v| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply]
  change u*u+v*v ≤ _
  nlinarith only [sq_abs u,sq_abs v,mul_nonneg (abs_nonneg u) (abs_nonneg v)]

theorem weight_norm (x : Pt) : weight I x = ‖asComplex (I.x.d x,I.y.d x)‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (asComplex (I.x.d x,I.y.d x))),
    Complex.sq_norm,Complex.normSq_apply]
  simp only [weight,sq,asComplex]

theorem weight_integrable [IsFiniteMeasure μ] : Integrable (weight I) μ := by
  apply (I.x.integrable.abs.add I.y.integrable.abs).mono'
    (weight_measurable I).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (weight_nonneg I x),weight_norm]
  exact norm_bound _ _

theorem signed_at (hn : normal V = I.normal V.p) (hj : I.Jump V.p) :
    signed I V V.p = weight I V.p := by
  have hu := hj.normal
  unfold unit norm2 dot at hu
  have he : signed I V V.p = G.size V.p := by
    rw [signed,hn,hj.first,hj.second]
    linear_combination G.size V.p * hu
  rw [he,weight,hj.first,hj.second,
    show (G.size V.p * (I.normal V.p).1)^2 + (G.size V.p * (I.normal V.p).2)^2 =
      G.size V.p ^ 2 by linear_combination G.size V.p ^ 2 * hu,
    Real.sqrt_sq hj.size.le]

theorem signed_gap (hn : normal V = I.normal V.p) (hj : I.Jump V.p) (x : Pt) :
    |weight I x-signed I V x| ≤ 2*(|I.x.d x-I.x.d V.p| + |I.y.d x-I.y.d V.p|) := by
  have h₁ : |weight I x-weight I V.p| ≤
      |I.x.d x-I.x.d V.p| + |I.y.d x-I.y.d V.p| := by
    rw [weight_norm,weight_norm]
    apply (abs_norm_sub_norm_le _ _).trans
    exact norm_bound _ _
  have hu := normal_unit V
  unfold unit norm2 dot at hu
  have hv : |(normal V).1| ≤ 1 ∧ |(normal V).2| ≤ 1 := by
    constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith
  have h₂ : |signed I V V.p-signed I V x| ≤
      |I.x.d x-I.x.d V.p| + |I.y.d x-I.y.d V.p| := by
    rw [abs_sub_comm,show signed I V x - signed I V V.p =
      (normal V).1*(I.x.d x-I.x.d V.p)+(normal V).2*(I.y.d x-I.y.d V.p)
        by unfold signed; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hv.1)
      (mul_le_of_le_one_left (abs_nonneg _) hv.2)
  rw [signed_at I hn hj] at h₂
  exact (abs_sub_le (weight I x) (weight I V.p) (signed I V x)).trans
    (by linarith only [h₁,h₂])

theorem perimeter_apply {U : Set Pt} (hm : MeasurableSet U) :
    I.perimeter.real U = ∫ x, U.indicator (weight I) x ∂μ := by
  rw [I.perimeter_eq]
  change (μ.withDensity (fun x => ENNReal.ofReal (weight I x))).real U = _
  rw [Measure.real,withDensity_apply _ hm,integral_indicator hm,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (weight_nonneg I))
      (weight_measurable I).aestronglyMeasurable]

def pert (t x : Pt) := |I.x.d x-I.x.d t| + |I.y.d x-I.y.d t|

variable [IsFiniteMeasure μ]

theorem pert_integrable (t : Pt) : Integrable (pert I t) μ :=
  (I.x.integrable.sub (integrable_const _)).abs.add
    (I.y.integrable.sub (integrable_const _)).abs

theorem test_departure (hn : normal V = I.normal V.p) (hj : I.Jump V.p)
    (f : Cutoff) (hf : f.rOut ≤ 1) (hr : 0 < r) :
    |(∫ x, window V f r x * weight I x ∂μ) -
        ∫ x, window V f r x * signed I V x ∂μ| ≤
      2 * ∫ x in Metric.closedBall V.p (2*r), pert I V.p x ∂μ := by
  let E := Metric.closedBall V.p (2*r)
  have hm : MeasurableSet E := measurableSet_closedBall
  have h₁ : Integrable (fun x => window V f r x * weight I x) μ := by
    simp_rw [mul_comm (window V f r _)]
    exact int_test (weight_integrable I) (window_test V f hr)
  have h₂ : Integrable (fun x => window V f r x * signed I V x) μ := by
    simp_rw [mul_comm (window V f r _)]
    exact int_test (signed_integrable I V) (window_test V f hr)
  rw [← integral_indicator hm,← integral_const_mul]
  apply int_close h₁ h₂ (((pert_integrable I V.p).indicator hm).const_mul _)
  filter_upwards with x
  by_cases h : x ∈ E
  · rw [Set.indicator_of_mem h,← mul_sub,abs_mul,abs_of_nonneg (window_range V f r x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (window_range V f r x).2).trans
      (signed_gap I hn hj x)
  have hh : 2*r < dist x V.p := lt_of_not_ge (fun he => h (Metric.mem_closedBall.mpr he))
  rw [Set.indicator_of_notMem h,outside f hf hr hh]
  simp


theorem test_flux (hp : Profile K A z) (hz : Integrable z) (ht : V.Trace z)
    (hn : normal V = I.normal V.p) (hj : I.Jump V.p)
    (hx : Flat μ I.x.d V.p) (hy : Flat μ I.y.d V.p)
    (f : Cutoff) (hf : f.rOut ≤ 1) (hd : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      |(∫ x, window V f r x * weight I x ∂μ) - r * ∫ t, f t| ≤ δ*r := by
  have h := Trace.zoom (by norm_num : (0:ℝ)<2)
  filter_upwards [self_mem_nhdsWithin,signed_flux I hp hz ht f hf (half_pos hd),
    h.eventually (hx (δ/16) (by positivity)),h.eventually (hy (δ/16) (by positivity))]
    with r hr hs h₁ h₂
  change 0 < r at hr
  have he := test_departure I hn hj f hf hr
  have ha := (I.x.integrable.sub (integrable_const (I.x.d V.p))).abs
  have hb := (I.y.integrable.sub (integrable_const (I.y.d V.p))).abs
  simp only [Pi.sub_apply] at ha hb
  unfold pert at he
  rw [integral_add (ha.integrableOn (s:=Metric.closedBall V.p (2*r)))
    (hb.integrableOn (s:=Metric.closedBall V.p (2*r)))] at he
  exact (abs_sub_le _ (∫ x, window V f r x * signed I V x ∂μ) _).trans
    (by linarith only [he,hs,h₁,h₂])

theorem test_sandwich (V : View) (f g : Cutoff) (hf : f.rOut ≤ 1/2)
    (hg : 1/2 ≤ g.rIn) (hr : 0 < r) :
    (∫ x, window V f r x * weight I x ∂μ) ≤ I.perimeter.real (Trace.square V r) ∧
    I.perimeter.real (Trace.square V r) ≤ ∫ x, window V g r x * weight I x ∂μ := by
  have hm := (Trace.square_closed V r).measurableSet
  have hi (f : Cutoff) : Integrable (fun x => window V f r x * weight I x) μ := by
    simp_rw [mul_comm (window V f r _)]
    exact int_test (weight_integrable I) (window_test V f hr)
  rw [perimeter_apply I hm]
  constructor
  · apply integral_mono (hi f) ((weight_integrable I).indicator hm)
    intro x
    by_cases hx : x ∈ Trace.square V r
    · rw [Set.indicator_of_mem hx]
      exact mul_le_of_le_one_left (weight_nonneg I x) (window_range V f r x).2
    change window V f r x * weight I x ≤ _
    change ¬V.radial x ≤ r/2 at hx
    rw [Set.indicator_of_notMem (show x ∉ Trace.square V r from hx),
      window_zero f hr (by linarith only [hx,mul_le_mul_of_nonneg_right hf hr.le]),zero_mul]
  apply integral_mono ((weight_integrable I).indicator hm) (hi g)
  intro x
  by_cases hx : x ∈ Trace.square V r
  · rw [Set.indicator_of_mem hx]
    change _ ≤ window V g r x * weight I x
    change V.radial x ≤ r/2 at hx
    rw [window_one g hr (by linarith only [hx,mul_le_mul_of_nonneg_right hg hr.le]),one_mul]
  rw [Set.indicator_of_notMem hx]
  exact mul_nonneg (window_range V g r x).1 (weight_nonneg I x)

theorem squeeze (V : View)
    (h : ∀ f : Cutoff, f.rOut ≤ 1 → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ r in 𝓝[>] (0:ℝ),
        |(∫ x, window V f r x * weight I x ∂μ) - r * ∫ t, f t| ≤ δ*r) :
    Trace.Density I.perimeter V 1 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := min (ε/4) (1/4)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hs : d ≤ 1/4 := min_le_right _ _
  have hl : 3*d < ε := by linarith only [show d ≤ ε/4 from min_le_left _ _,hε]
  let f : Cutoff := ⟨1/2-d,1/2,by linarith,by linarith⟩
  let g : Cutoff := ⟨1/2,1/2+d,by norm_num,by linarith⟩
  have hf : 1-2*d ≤ ∫ t, f t :=
    le_trans (by change 1-2*d ≤ 2*(1/2-d); linarith) (mass_bounds f).1
  have hg : (∫ t, g t) ≤ 1+2*d :=
    (mass_bounds g).2.trans (by change 2*(1/2+d) ≤ _; linarith)
  filter_upwards [self_mem_nhdsWithin,h f (by change (1/2:ℝ) ≤ 1; norm_num) d hd,
    h g (by change 1/2+d ≤ 1; linarith) d hd] with r hr h₁ h₂
  change 0 < r at hr
  obtain ⟨ha,hb⟩ := test_sandwich I V f g le_rfl le_rfl hr
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hr]
    linarith only [ha,(abs_le.mp h₁).1,mul_le_mul_of_nonneg_left hf hr.le,
      mul_lt_mul_of_pos_left hl hr]
  rw [sub_lt_iff_lt_add,div_lt_iff₀ hr]
  linarith only [hb,(abs_le.mp h₂).2,mul_le_mul_of_nonneg_left hg hr.le,
    mul_lt_mul_of_pos_left hl hr]

end Square

namespace Push.Chain.Interface

variable {μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {V : View}
variable {K : Set Pt} {A r δ : ℝ} {φ : Pt → ℝ}

/-- The perimeter carried by a flat trace has density one in aligned
squares. Only the two occupation derivatives require differentiation
with respect to the reference measure. -/
theorem density [IsFiniteMeasure μ] (I : Interface G) (hp : Profile K A z) (hz : Integrable z)
    (ht : V.Trace z) (hn : rot V.e V.ν = I.normal V.p) (hj : I.Jump V.p)
    (hx : Flat μ I.x.d V.p) (hy : Flat μ I.y.d V.p) : Trace.Density I.perimeter V 1 :=
  Square.squeeze I V (fun f hf _ hd => Square.test_flux I hp hz ht hn hj hx hy f hf hd)

end Push.Chain.Interface

end PlanarLJ.Cap
