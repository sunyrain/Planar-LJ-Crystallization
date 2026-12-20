import GaussMass
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

open FourierTransform

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {a z : α → ℂ}

def liftPlane (μ : Measure α) (a z : α → ℂ) (v : ℂ) := mix μ a z (‖v‖^2)

theorem atom_plane {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun v : ℂ => atom z (‖v‖^2)) := by
  have hp : 0 < (↑Real.pi*z : ℂ).re := by rw [Complex.re_ofReal_mul]; positivity
  simpa [atom] using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hp 0 (0:ℂ)

theorem atom_fourier {z : ℂ} (hz : 0 < z.re) (w : ℂ) :
    𝓕 (fun v : ℂ => atom z (‖v‖^2)) w = 1/z * atom (1/z) (‖w‖^2) := by
  have he := damped_wave zero_lt_one hz w
  simp only [Complex.ofReal_one,mul_one,one_mul,one_pow,neg_mul] at he
  simp only [atom,Complex.ofReal_pow,neg_mul]
  rw [he]
  congr 2
  ring

theorem atom_mass {z : ℂ} (hz : 0 < z.re) :
    (∫ v : ℂ, ‖atom z (‖v‖^2)‖) = 1/z.re := by
  have he := atom_fourier (z := ↑z.re) hz 0
  rw [Real.fourierIntegral_eq'] at he
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [atom_norm]
  simpa [atom] using he

theorem Admissible.plane (h : Admissible μ a z) :
    Integrable (fun p : α × ℂ => a p.1 * atom (z p.1) (‖p.2‖^2)) (μ.prod volume) := by
  have ha := h.ma
  have hz := h.mz
  rw [integrable_prod_iff (by unfold atom; fun_prop)]
  constructor
  · filter_upwards [h.pos] with x hx
    exact (atom_plane hx).const_mul _
  · apply h.moment.congr
    filter_upwards [h.pos] with x hx
    simp only [norm_mul,integral_const_mul,atom_mass hx,mul_one_div]

variable [SFinite μ]

theorem Admissible.plane_int (h : Admissible μ a z) :
    Integrable (liftPlane μ a z) := h.plane.integral_prod_right

omit [SFinite μ] in
theorem Admissible.plane_cont (h : Admissible μ a z) :
    Continuous (liftPlane μ a z) := by
  have ha := h.ma
  have hz := h.mz
  refine continuous_of_dominated (bound := fun x => ‖a x‖)
    (fun v => (h.at_s (sq_nonneg ‖v‖)).1) ?_ h.mass.norm ?_
  · intro v
    filter_upwards [h.pos] with x hx
    rw [norm_mul,atom_norm]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [Real.exp_le_one_iff,neg_mul,neg_mul]
    exact neg_nonpos.mpr (by positivity)
  · exact Eventually.of_forall fun x => by unfold atom; fun_prop

def oscill (w v : ℂ) := Complex.exp (↑(-2*Real.pi*inner ℝ v w)*Complex.I)

theorem oscill_norm (w v : ℂ) : ‖oscill w v‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem Admissible.plane_fourier (h : Admissible μ a z) (w : ℂ) :
    𝓕 (liftPlane μ a z) w = liftPlane μ (dualAmp 1 a z) (partner 1 ∘ z) w := by
  have ha := h.ma
  have hz := h.mz
  let f := fun v : ℂ => fun x => oscill w v * (a x * atom (z x) (‖v‖^2))
  have hi : Integrable (Function.uncurry f) (volume.prod μ) := by
    apply h.plane.swap.norm.mono'
    · unfold f Function.uncurry oscill atom
      fun_prop
    refine Eventually.of_forall fun p => ?_
    simp only [Function.uncurry,f,norm_mul,oscill_norm,one_mul,Function.comp_apply,Prod.fst_swap,
      Prod.snd_swap,le_refl]
  rw [Real.fourierIntegral_eq']
  change (∫ v, oscill w v * (∫ x, a x * atom (z x) (‖v‖^2) ∂μ)) = _
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [h.pos] with x hx
  have hf := atom_fourier hx w
  rw [Real.fourierIntegral_eq'] at hf
  change (∫ v, oscill w v * atom (z x) (‖v‖^2)) = _ at hf
  simp only [f,dualAmp,partner,Function.comp_apply,Complex.ofReal_one,one_pow,one_mul]
  simp_rw [mul_left_comm (oscill w _) (a x),integral_const_mul,hf]
  ring

end PlanarLJ.Spectral
