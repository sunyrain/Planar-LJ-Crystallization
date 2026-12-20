import InterpPeriod
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- The same endpoint principle covers a single frequency (lo=hi)
and a closed band. X controls both the amplitude and the complex rate. -/
def X (β k t : ℝ) := 1/(β^2*(k^2+t^2))
def slopeSq (β k v t : ℝ) := Real.pi^2*(v^2+(4/3-2*k*v)*X β k t)
def drift (β k v t : ℝ) := Real.pi*(v-k*X β k t)

theorem freq_sq (k t : ℝ) : ‖(k:ℂ)-Complex.I*t‖^2 = k^2+t^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp
  ring

theorem X_anti {β k s t : ℝ} (hb : 0 < β) (hk : 0 < k) (hst : |s| ≤ |t|) :
    X β k t ≤ X β k s := by
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  exact mul_le_mul_of_nonneg_left (add_le_add_left (sq_le_sq.mpr hst) _) (sq_nonneg _)

theorem amp_sq {β : ℝ} (hb : 0 < β) (k t : ℝ) :
    ‖1/((β:ℂ)*(k-Complex.I*t))‖^2 = X β k t := by
  rw [norm_div,norm_one,norm_mul,Complex.norm_of_nonneg hb.le,div_pow,mul_pow,
    one_pow,freq_sq]; rfl

theorem weighted_re (β k v t : ℝ) :
    ((Real.pi:ℂ)*(v-partner β (k-Complex.I*t))).re = drift β k v t := by
  rw [Complex.re_ofReal_mul,Complex.sub_re,Complex.ofReal_re,partner_re,freq_sq]
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    zero_mul,Complex.ofReal_im,mul_zero,sub_zero]
  unfold drift X
  ring

variable {B : Bulk ℝ}

theorem partner_sq (hb : B.correct) (k t : ℝ) :
    ‖partner B.b (k-Complex.I*t)‖^2 = 4/3*X B.b k t := by
  rw [partner,norm_div,norm_one,norm_mul,norm_pow,Complex.norm_of_nonneg hb.1.le,
    div_pow,mul_pow,one_pow,freq_sq,X,show B.b^2 = 3/4 by nlinarith [hb.2.1]]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem rate_sq (hb : B.correct) (k v t : ℝ) :
    ‖(Real.pi:ℂ)*(v-partner B.b (k-Complex.I*t))‖^2 = slopeSq B.b k v t := by
  rw [norm_mul,Complex.norm_of_nonneg Real.pi_pos.le,mul_pow,Complex.sq_norm,
    Complex.normSq_sub,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq,
    partner_sq hb,Complex.re_ofReal_mul,Complex.conj_re,partner_re,freq_sq]
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    zero_mul,Complex.ofReal_im,mul_zero,sub_zero]
  unfold slopeSq X
  ring

structure BandBound (β k v lo hi A L r : ℝ) : Prop where
  amp : Real.sqrt (X β k lo) ≤ A
  rate : Real.sqrt (slopeSq β k v lo) ≤ L
  step : Real.exp (drift β k v hi) ≤ r
  decay : r < 1

variable {k v lo hi A L r t : ℝ}

theorem BandBound.complex (hb : B.correct) (hk : 0 < k) (hv : 0 ≤ 4/3-2*k*v)
    (ht : |lo| ≤ |t| ∧ |t| ≤ |hi|) (h : BandBound B.b k v lo hi A L r) :
    ‖1/((B.b:ℂ)*(k-Complex.I*t))‖ ≤ A ∧
    ‖(Real.pi:ℂ)*(v-partner B.b (k-Complex.I*t))‖ ≤ L ∧
    Real.exp (drift B.b k v t) ≤ r := by
  have ha := X_anti hb.1 hk ht.1
  have hd := X_anti hb.1 hk ht.2
  refine ⟨le_trans (Real.le_sqrt_of_sq_le ((amp_sq hb.1 k t).trans_le ha)) h.amp,
    le_trans (Real.le_sqrt_of_sq_le ?_) h.rate,le_trans (Real.exp_le_exp.mpr ?_) h.step⟩
  · rw [rate_sq hb]
    unfold slopeSq
    gcongr
  unfold drift
  gcongr

end Interpolation

end PlanarLJ.Spectral
