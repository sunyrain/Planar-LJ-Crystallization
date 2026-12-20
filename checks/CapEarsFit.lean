import CapEarsGood

open PlanarLJ.Model PlanarLJ.Analysis PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Flux
open scoped ComplexConjugate

variable {x y z : ℂ}

def phase (x : ℂ) : ℂ := x^6/(‖x‖^6:ℝ)

theorem phase_unit (hp : 0 < ‖x‖) : ‖phase x‖ = 1 := by
  rw [phase,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    div_self (by positivity)]

private theorem phase_error (hp : 0 < ‖x‖) (hu : ‖x‖ ≤ 102/100) :
    ‖x^6-phase x‖ ≤ 4*|dev x| := by
  have he : x^6-phase x = phase x * ((‖x‖^6-1:ℝ):ℂ) := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,mul_sub,mul_one,phase,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))]
  rw [he,norm_mul,phase_unit hp,one_mul,Complex.norm_real,Real.norm_eq_abs,
    show ‖x‖^6-1 = (‖x‖^4+‖x‖^2+1) * dev x by unfold dev; ring,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖x‖^4+‖x‖^2+1)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith only [pow_le_pow_left₀ hp.le hu 2,pow_le_pow_left₀ hp.le hu 4]

/-- The same symmetric quadratic controls the spread of the phases. -/
theorem sixth_difference (h : x+y+z = 0) (hx : ‖x‖ ≤ 102/100) (hy : ‖y‖ ≤ 102/100) :
    ‖y^6-x^6‖ ≤ 5*‖x*y+y*z+z*x‖ := by
  have he : y^6-x^6 = (y^3+x^3)*(x-y)*(x*y+y*z+z*x) := by
    rw [show z = -(x+y) by linear_combination h]
    ring
  have h₁ : ‖y^3+x^3‖ ≤ 22/10 := by
    apply (norm_add_le _ _).trans
    rw [norm_pow,norm_pow]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hx 3,pow_le_pow_left₀ (norm_nonneg _) hy 3]
  have h₂ : ‖x-y‖ ≤ 21/10 := by linarith only [norm_sub_le x y,hx,hy]
  rw [he,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)).trans
    (by norm_num)) (norm_nonneg _)

private theorem radial_error {t : ℝ} (hl : -1/20 ≤ t) (hu : t ≤ 1/20) :
    |P t - (1+t)| ≤ 8*|t| := by
  have hb := mul_nonneg (show 0 ≤ t+1/20 by linarith) (show 0 ≤ 1/20-t by linarith)
  unfold P
  split
  · rw [show 1+t*(t*(100*t-15)-5)-(1+t) = (-6-15*t+100*t^2)*t by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by nlinarith,by nlinarith⟩) (abs_nonneg _)
  rw [show 1+t*(4*t-5)-(1+t) = (4*t-6)*t by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)

private theorem minus_error (hl : 98/100 ≤ ‖x‖) (hu : ‖x‖ ≤ 102/100) :
    ‖shortFlux x - x^6*conj x‖ ≤ 9*|dev x| := by
  have hr := radial_error (t := dev x)
    (by unfold dev; nlinarith only [pow_le_pow_left₀ (by norm_num) hl 2])
    (by unfold dev; linarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2])
  have he : shortFlux x - x^6*conj x = x^5*((P (dev x)-(1+dev x) : ℝ) : ℂ) := by
    rw [shortFlux,scaled,Complex.ofReal_sub,recover,← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj]
    ring
  rw [he,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  have hh := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 5) hr (abs_nonneg _) (by norm_num)
  linarith only [hh,abs_nonneg (dev x)]

def Agrees (u w : ℂ) (s : ℝ) : Prop :=
  ‖u^7-w*u‖ ≤ 64*s ∧ ‖shortFlux u-w*conj u‖ ≤ 64*s

variable {s : ℝ}

private theorem agree (hl : 98/100 ≤ ‖y‖) (hu : ‖y‖ ≤ 102/100) (hd : |dev y| ≤ 3*s)
    (he : ‖y^6-z‖ ≤ 27*s) : Agrees y z s := by
  have hp : 0 ≤ s := by linarith only [hd,abs_nonneg (dev y)]
  have hm := mul_le_mul he hu (norm_nonneg _) (by positivity)
  constructor
  · rw [show y^7-z*y = (y^6-z)*y by ring,norm_mul]
    linarith only [hm,hp]
  rw [show shortFlux y-z*conj y = (shortFlux y-y^6*conj y)+(y^6-z)*conj y by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_conj]
  linarith only [hm,hp,minus_error hl hu,hd]

theorem coherent (h : x+y+z = 0)
    (hx : ‖x‖ ∈ Set.Icc (98/100:ℝ) (102/100)) (hy : ‖y‖ ∈ Set.Icc (98/100:ℝ) (102/100))
    (hs : 0 ≤ s) (hd : dev x^2+dev y^2+dev z^2 ≤ 5*s^2) :
    Agrees x (phase x) s ∧ Agrees y (phase x) s := by
  have ha : |dev x| ≤ 3*s := abs_le_of_sq_le_sq
    (by linarith only [hd,sq_nonneg (dev y),sq_nonneg (dev z),sq_nonneg s]) (by positivity)
  have hb : |dev y| ≤ 3*s := abs_le_of_sq_le_sq
    (by linarith only [hd,sq_nonneg (dev x),sq_nonneg (dev z),sq_nonneg s]) (by positivity)
  have hc : ‖x*y+y*z+z*x‖ ≤ 3*s := le_of_sq_le_sq
    (by linarith only [seventh_variance h,hd,sq_nonneg (dev x+dev y+dev z),sq_nonneg s])
    (by positivity)
  have he := phase_error (by linarith only [hx.1] : 0 < ‖x‖) hx.2
  refine ⟨agree hx.1 hx.2 ha (by linarith only [he,ha,hs]),agree hy.1 hy.2 hb ?_⟩
  linarith only [norm_sub_le_norm_sub_add_norm_sub (y^6) (x^6) (phase x),
    sixth_difference h hx.2 hy.2,hc,he,ha]

end PlanarLJ.Cap.Flux
