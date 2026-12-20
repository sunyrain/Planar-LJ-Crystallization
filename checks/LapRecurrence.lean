import LapFamily
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Laplace

variable {t y : ℝ}

theorem dens_slope (p : ℤ) (t : ℝ) (hy : 0 < y) :
    HasDerivAt (dens (p+2) t)
      (((p:ℝ)+2)*dens (p+1) t y + t*dens p t y) y := by
  have hd := (hasDerivAt_zpow (p+2) y (Or.inl hy.ne')).fun_mul
    (((hasDerivAt_const y (-t)).fun_div (hasDerivAt_id' y) hy.ne').exp)
  apply (hd.congr_of_eventuallyEq ?_).congr_deriv
  · simp only [dens,if_neg hy.ne',show p+2-1=p+1 by ring,zpow_add₀ hy.ne',
      zpow_ofNat,Int.cast_add,Int.cast_ofNat]
    field_simp
    ring
  filter_upwards [eventually_ne_nhds hy.ne'] with s hs
  exact if_neg hs

theorem gradient (p : ℤ) (m : ℕ) (t : ℝ) (hy : 0 < y) :
    HasDerivAt (integrand (p+2) m t)
      (((p:ℝ)+2)*integrand (p+1) m t y + t*integrand p m t y -
        m*integrand (p+2) (m-1) t y) y := by
  apply (((((hasDerivAt_id' y).const_sub 1).pow m)).fun_mul (dens_slope p t hy)).congr_deriv
  simp only [integrand,Pi.pow_apply]
  ring

/-- A single endpoint identity gives both the polynomial moments and
the positive continued fraction for inverse powers. -/
theorem parts (p : ℤ) (m : ℕ) (ht : 0 < t) :
    ((p:ℝ)+2)*L (p+1) m t + t*L p m t - m*L (p+2) (m-1) t =
      (0:ℝ)^m * Real.exp (-t) := by
  let f := fun y => ((p:ℝ)+2)*integrand (p+1) m t y + t*integrand p m t y -
    m*integrand (p+2) (m-1) t y
  have hi := (integrand_int (p+1) m ht).const_mul ((p:ℝ)+2)
  have hj := (integrand_int p m ht).const_mul t
  have hk := (integrand_int (p+2) (m-1) ht).const_mul (m:ℝ)
  have hh : Integrable f smallMeasure := (hi.add hj).sub hk
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := f) zero_le_one (integrand_cont (p+2) m ht)
    (fun _ hy => gradient p m t hy.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hh)
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  change (∫ y, f y ∂smallMeasure) = _ at he
  unfold f at he
  have had : Integrable (fun y => ((p:ℝ)+2)*integrand (p+1) m t y + t*integrand p m t y)
      smallMeasure := hi.add hj
  rw [integral_sub had hk,integral_add hi hj,
    integral_const_mul,integral_const_mul,integral_const_mul] at he
  simpa only [L,integrand,dens,one_ne_zero,if_neg,if_pos,one_zpow,one_mul,sub_self,
    mul_zero,sub_zero,div_one] using he

theorem adjacent (p : ℤ) (m : ℕ) (ht : 0 < t) :
    L (p+1) m t = L p m t - L p (m+1) t := by
  rw [L,L,L,← integral_sub (integrand_int p m ht) (integrand_int p (m+1) ht)]
  apply integral_congr_ae
  filter_upwards [small_pos] with y hy
  simp only [integrand,dens,if_neg hy.1.ne',zpow_add₀ hy.1.ne',zpow_one,pow_succ]
  ring

theorem first (p : ℤ) (ht : 0 < t) :
    ((p:ℝ)+2)*J (p+1) t + t*J p t = Real.exp (-t) := by
  simpa [J] using parts p 0 ht

theorem scaled_first (p : ℤ) (ht : 0 < t) :
    ((p:ℝ)+2)*M (p+1) t + t*M p t = 1 := by
  unfold M
  rw [mul_left_comm,mul_left_comm t,← mul_add,first p ht,Real.exp_neg]
  exact mul_inv_cancel₀ (Real.exp_pos t).ne'

theorem cf_start (p : ℤ) (ht : 0 < t) :
    (t+p+2)*L p 0 t - ((p:ℝ)+2)*L p 1 t = Real.exp (-t) := by
  have h := parts p 0 ht
  rw [adjacent _ _ ht] at h
  norm_num at h
  linarith only [h]

theorem cf_step (p : ℤ) (m : ℕ) (ht : 0 < t) :
    (t+p+2+2*(m+1:ℝ))*L p (m+1) t - ((p:ℝ)+2+(m+1))*L p (m+2) t =
      (m+1:ℝ)*L p m t := by
  have h := parts p (m+1) ht
  have e : L (p+2) m t = L (p+1) m t - L (p+1) (m+1) t :=
    by rw [show (p:ℤ)+2 = p+1+1 by ring,adjacent (p+1) m ht]
  rw [Nat.add_sub_cancel,e,adjacent _ _ ht,adjacent _ _ ht] at h
  norm_num at h
  linarith only [h]

end Laplace

end Interpolation

end PlanarLJ.Spectral
