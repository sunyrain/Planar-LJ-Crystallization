import CapEarsFit

noncomputable section
namespace PlanarLJ.Cap.Flux
open scoped ComplexConjugate

/-- Real-linear maps from the plane to the complex plane, specified by
their values on the coordinate unit vectors. -/
def evalForm (L : ℂ × ℂ) (x : ℂ) := (x.re:ℂ)*L.1 + (x.im:ℂ)*L.2

def jac (x y : ℂ) := x.re*y.im - x.im*y.re

def fit (x y r s : ℂ) : ℂ × ℂ :=
  (((y.im:ℂ)*r-(x.im:ℂ)*s)/(jac x y:ℂ),((x.re:ℂ)*s-(y.re:ℂ)*r)/(jac x y:ℂ))

variable {x y z : ℂ} {t : ℝ}

theorem jac_lower (h : x+y+z = 0)
    (hx : ‖x‖^2 ∈ Set.Icc (0.96:ℝ) 1.041) (hy : ‖y‖^2 ∈ Set.Icc (0.96:ℝ) 1.041)
    (hz : ‖z‖^2 ∈ Set.Icc (0.96:ℝ) 1.041) (hp : 0 < jac x y) : 3/4 ≤ jac x y := by
  have he : 4*jac x y^2 = 4*‖x‖^2*‖y‖^2 - (‖x‖^2+‖y‖^2-‖z‖^2)^2 := by
    rw [show z = -(x+y) by linear_combination h]
    simp only [jac,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.neg_re,
      Complex.neg_im,Complex.add_re,Complex.add_im]
    ring
  have hd : ‖x‖^2+‖y‖^2-‖z‖^2 ∈ Set.Icc (0:ℝ) 1.13 := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]
  nlinarith only [hp,he,pow_le_pow_left₀ hd.1 hd.2 2,
    mul_le_mul hx.1 hy.1 (by norm_num) (sq_nonneg _)]

theorem fit_eq (h : 0 < jac x y) (r s : ℂ) :
    evalForm (fit x y r s) x = r ∧ evalForm (fit x y r s) y = s := by
  have hn : (jac x y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  simp only [evalForm,fit]
  constructor <;> field_simp <;> rw [jac,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul]
    <;> ring

theorem fit_last (h : x+y+z = 0) (hp : 0 < jac x y) (r s q : ℂ) :
    evalForm (fit x y r s) z - q = -(r+s+q) := by
  obtain ⟨hr,hs⟩ := fit_eq hp r s
  have hz : ∀ L, evalForm L z = -(evalForm L x + evalForm L y) := by
    intro L
    rw [show z = -(x+y) by linear_combination h]
    simp only [evalForm,Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im,
      Complex.ofReal_neg,Complex.ofReal_add]
    ring
  rw [hz,hr,hs]
  ring

private theorem component {s d p q : ℝ} {u r w : ℂ} (hs : 0 ≤ s) (hd : 3/4 ≤ d)
    (hp : |p| ≤ 102/100) (hq : |q| ≤ 102/100) (hr : ‖r‖ ≤ 64*s) (hw : ‖w‖ ≤ 64*s)
    (he : (d:ℂ)*u = (p:ℂ)*r-(q:ℂ)*w) : ‖u‖ ≤ 180*s := by
  have hm := norm_sub_le ((p:ℂ)*r) ((q:ℂ)*w)
  rw [← he,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < d)] at hm
  linarith only [hs,hm,mul_le_mul hp hr (norm_nonneg _) (by norm_num),
    mul_le_mul hq hw (norm_nonneg _) (by norm_num),mul_le_mul_of_nonneg_right hd (norm_nonneg u)]

theorem fit_error (L : ℂ × ℂ) {r s : ℂ} (ht : 0 ≤ t) (hd : 3/4 ≤ jac x y)
    (hx : ‖x‖ ≤ 102/100) (hy : ‖y‖ ≤ 102/100) (hr : ‖r-evalForm L x‖ ≤ 64*t)
    (hs : ‖s-evalForm L y‖ ≤ 64*t) : ‖fit x y r s - L‖ ≤ 180*t := by
  obtain ⟨he,hf⟩ := fit_eq (by linarith : 0 < jac x y) r s
  rw [← he] at hr
  rw [← hf] at hs
  rw [Prod.norm_def,max_le_iff]
  constructor
  · apply component ht hd ((Complex.abs_im_le_norm _).trans hy)
      ((Complex.abs_im_le_norm _).trans hx) hr hs
    simp only [Prod.fst_sub,jac,evalForm,Complex.ofReal_sub,Complex.ofReal_mul]
    ring
  apply component ht hd ((Complex.abs_re_le_norm _).trans hx)
    ((Complex.abs_re_le_norm _).trans hy) hs hr
  simp only [Prod.snd_sub,jac,evalForm,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

def modelForm (w : ℂ) (minus : Bool) : ℂ × ℂ :=
  (w,if minus then -Complex.I*w else Complex.I*w)

theorem eval_model (w v : ℂ) (minus : Bool) :
    evalForm (modelForm w minus) v = w * (if minus then conj v else v) := by
  cases minus
  · change (v.re:ℂ)*w + (v.im:ℂ)*(Complex.I*w) = w*v
    linear_combination w * Complex.re_add_im v
  change (v.re:ℂ)*w + (v.im:ℂ)*(-Complex.I*w) = w*conj v
  have he := Complex.re_add_im (conj v)
  rw [Complex.conj_re,Complex.conj_im,Complex.ofReal_neg] at he
  linear_combination w * he

end PlanarLJ.Cap.Flux
