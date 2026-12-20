import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
noncomputable section
open MeasureTheory Filter Topology
namespace PlanarLJ.Cap.Quant

def cum (f : ℝ → ℝ) (x : ℝ) := ∫ t in Set.Iic x, f t
def fraction (f : ℝ → ℝ) (x : ℝ) := cum f x / (∫ t, f t)

structure Density (f : ℝ → ℝ) : Prop where
  integrable : Integrable f
  nonneg : ∀ᵐ x, 0 ≤ f x

/-- The target may vanish continuously or jump to zero at either
endpoint. No regularity of the source density is needed. -/
structure Target (g : ℝ → ℝ) (a b : ℝ) : Prop extends Density g where
  lt : a < b
  positive : ∀ x ∈ Set.Ioo a b, 0 < g x
  regular : ContinuousOn g (Set.Ioo a b)
  outside : ∀ᵐ x, x ∉ Set.Icc a b → g x = 0

variable {f g : ℝ → ℝ} {a b x y : ℝ}

theorem cum_sub (hf : Integrable f) (x y : ℝ) :
    cum f y - cum f x = ∫ t in x..y, f t :=
  intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn

theorem cum_primitive (hf : Integrable f) :
    cum f = fun y => cum f 0 + ∫ t in (0:ℝ)..y, f t := by
  ext y
  rw [← cum_sub hf]
  ring

theorem cum_continuous (hf : Integrable f) : Continuous (cum f) := by
  rw [cum_primitive hf]
  exact continuous_const.add (hf.continuous_primitive _)

theorem cum_deriv (hf : Integrable f) (hx : ContinuousAt f x) :
    HasDerivAt (cum f) (f x) x := by
  rw [cum_primitive hf]
  exact (intervalIntegral.integral_hasDerivAt_right hf.intervalIntegrable
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hx).const_add _

theorem interval_sub (x y : ℝ) : Set.uIoc x y ⊆ Metric.closedBall x ‖y-x‖ := by
  intro t ht
  rw [Metric.mem_closedBall,Real.dist_eq,Real.norm_eq_abs,abs_le]
  rcases le_total x y with h|h
  · rw [Set.uIoc_of_le h] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> linarith only [ht.1,ht.2,h]
  rw [Set.uIoc_of_ge h] at ht
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  constructor <;> linarith only [ht.1,ht.2,h]

theorem cum_error (hf : Integrable f) (x y : ℝ) :
    ‖cum f y - cum f x - (y-x) * f x‖ ≤
      ∫ t in Metric.closedBall x ‖y-x‖, ‖f t-f x‖ := by
  rw [cum_sub hf,← smul_eq_mul,← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub hf.intervalIntegrable intervalIntegrable_const]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  have hi : IntegrableOn f (Metric.closedBall x ‖y-x‖) := hf.integrableOn
  have hh : IntegrableOn (fun _ => f x) (Metric.closedBall x ‖y-x‖) :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  exact setIntegral_mono_set (hi.sub hh).norm (Eventually.of_forall (fun _ => norm_nonneg _))
    (Eventually.of_forall (interval_sub x y))

/-- The interval defining the difference quotient is contained in the
centred differentiation ball and has half its length. -/
theorem ae_cum_deriv (hf : Integrable f) : ∀ᵐ x, HasDerivAt (cum f) (f x) x := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub
    hf.locallyIntegrable] with x hx
  apply hasDerivAt_iff_tendsto_slope.mpr
  have ht := (Besicovitch.tendsto_filterAt volume x).comp (tendsto_norm_sub_self_nhdsNE x)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(hx.comp ht).eventually_lt_const (half_pos hε),self_mem_nhdsWithin]
    with y h hy
  have hp : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have hv : volume.real (Metric.closedBall x ‖y-x‖) = 2*‖y-x‖ := by
    rw [Real.closedBall_eq_Icc,Real.volume_real_Icc_of_le (by linarith)]
    ring
  simp only [Function.comp_apply,setAverage_eq,smul_eq_mul,← div_eq_inv_mul,hv] at h
  rw [Real.dist_eq,slope_def_field,div_sub' (sub_ne_zero.mpr hy),abs_div,
    ← Real.norm_eq_abs,← Real.norm_eq_abs,div_lt_iff₀ hp]
  apply (cum_error hf x y).trans_lt
  linarith only [(div_lt_iff₀ (by positivity : 0 < 2*‖y-x‖)).mp h]

namespace Density
variable (hf : Density f)

include hf in
theorem mono : Monotone (cum f) := fun _ _ h =>
  setIntegral_mono_set hf.integrable.integrableOn (ae_restrict_of_ae hf.nonneg)
    (Eventually.of_forall (Set.Iic_subset_Iic.mpr h))

include hf in
theorem bounds (x : ℝ) : cum f x ∈ Set.Icc 0 (∫ t, f t) :=
  ⟨integral_nonneg_of_ae (ae_restrict_of_ae hf.nonneg),
    setIntegral_le_integral hf.integrable hf.nonneg⟩

include hf in
theorem interior (hx : HasDerivAt (cum f) (f x) x) (hp : 0 < f x) :
    cum f x ∈ Set.Ioo 0 (∫ t, f t) := by
  constructor
  · by_contra! h
    have he : IsLocalMin (cum f) x := Eventually.of_forall (fun y => h.trans (hf.bounds y).1)
    exact hp.ne' (he.hasDerivAt_eq_zero hx)
  by_contra! h
  have he : IsLocalMax (cum f) x := Eventually.of_forall (fun y => (hf.bounds y).2.trans h)
  exact hp.ne' (he.hasDerivAt_eq_zero hx)

include hf in
theorem fraction_mono : Monotone (fraction f) := fun _ _ h =>
  div_le_div_of_nonneg_right (hf.mono h) (integral_nonneg_of_ae hf.nonneg)

include hf in
theorem fraction_range (x : ℝ) : fraction f x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (hf.bounds x).1 (integral_nonneg_of_ae hf.nonneg),
    div_le_one_of_le₀ (hf.bounds x).2 (integral_nonneg_of_ae hf.nonneg)⟩

include hf in
theorem fraction_continuous : Continuous (fraction f) :=
  (cum_continuous hf.integrable).div_const _

include hf in
theorem fraction_deriv : ∀ᵐ x, HasDerivAt (fraction f) (f x / (∫ t, f t)) x := by
  filter_upwards [ae_cum_deriv hf.integrable] with x hx
  exact hx.div_const _

end Density

end PlanarLJ.Cap.Quant
