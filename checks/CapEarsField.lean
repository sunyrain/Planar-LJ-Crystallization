import CapEarsCovector

open PlanarLJ.Model PlanarLJ.Analysis PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push
open Flux

variable {X : Config ℝ} {a b c : Pt}

def vec (a b : Pt) : ℂ := asComplex b - asComplex a

theorem phase_vec (a b : Pt) : Flux.phase (vec a b) = asComplex (sixth (csub b a)) := by
  have hr (x y : Pt) : asComplex (rot x y) = asComplex x * asComplex y := by
    apply Complex.ext <;> simp only [asComplex,rot,Complex.mul_re,Complex.mul_im]
    ring
  have hs (t : ℝ) (x : Pt) : asComplex (scale t x) = (t:ℂ)*asComplex x := by
    apply Complex.ext <;> simp [asComplex,scale]
  have hn : ‖vec a b‖^2 = norm2 (csub b a) := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    rfl
  rw [Flux.phase,sixth,show (6:ℕ) = 2*3 from rfl,pow_mul,pow_mul,hn]
  simp only [hs,hr,Complex.ofReal_div,Complex.ofReal_one]
  change (vec a b ^ 2) ^ 3 / _ = _ * (vec a b * vec a b * vec a b * (vec a b * vec a b * vec a b))
  ring

theorem vec_sum (a b c : Pt) : vec a b + vec b c + vec c a = 0 := by
  unfold vec
  ring

private theorem band (h : bond a b) :
    ‖vec a b‖ ∈ Set.Icc (98/100:ℝ) (102/100) ∧ ‖vec a b‖^2 ∈ Set.Icc (0.96:ℝ) 1.041 := by
  rw [vec,← len_complex]
  have hp : 0 ≤ len a b := Real.sqrt_nonneg _
  exact ⟨⟨by nlinarith only [hp,h.1,len_sq a b],bond_upper h⟩,
    by rw [len_sq]; constructor <;> linarith only [h.1,h.2]⟩

theorem good_jac (hg : GoodTriple X a b c) : 3/4 ≤ jac (vec a b) (vec b c) := by
  obtain ⟨_,_,_,ht,h₁,h₂,h₃⟩ := hg
  apply jac_lower (vec_sum a b c) (band h₁).2 (band h₂).2 (band h₃).2
  have he : jac (vec a b) (vec b c) = PlanarLJ.Analysis.turn a b c := by
    simp only [jac,vec,asComplex,Complex.sub_re,Complex.sub_im,PlanarLJ.Analysis.turn,
      PlanarLJ.Model.cross,csub]
    ring
  rw [he]
  exact ht

def prescribed (X : Config ℝ) (minus : Bool) (a b : Pt) : ℂ :=
  if minus then edgeFlux X a b else seventh a b

theorem prescribed_neg (X : Config ℝ) (minus : Bool) (a b : Pt) :
    prescribed X minus b a = -prescribed X minus a b := by
  cases minus
  · exact seventh_neg a b
  exact edgeFlux_neg X a b

def localForm (X : Config ℝ) (minus : Bool) (a b c : Pt) : ℂ × ℂ :=
  fit (vec a b) (vec b c) (prescribed X minus a b) (prescribed X minus b c)

theorem localForm_eq (hg : GoodTriple X a b c) (minus : Bool) :
    evalForm (localForm X minus a b c) (vec a b) = prescribed X minus a b ∧
    evalForm (localForm X minus a b c) (vec b c) = prescribed X minus b c ∧
    evalForm (localForm X minus a b c) (vec c a) - prescribed X minus c a =
      -(prescribed X minus a b + prescribed X minus b c + prescribed X minus c a) := by
  have hp : 0 < jac (vec a b) (vec b c) := by linarith only [good_jac hg]
  obtain ⟨hu,hv⟩ := fit_eq hp (prescribed X minus a b) (prescribed X minus b c)
  exact ⟨hu,hv,fit_last (vec_sum a b c) hp _ _ _⟩

theorem localForm_third (hs : Loose X) (hg : GoodTriple X a b c) (minus : Bool) :
    ‖evalForm (localForm X minus a b c) (vec c a) - prescribed X minus c a‖ ≤
      104*strain (a,b,c) := by
  rw [(localForm_eq hg minus).2.2,norm_neg]
  cases minus
  · change ‖seventh a b + seventh b c + seventh c a‖ ≤ _
    linarith only [seventh_good hg,strain_nonneg (a,b,c)]
  exact edgeFlux_good hs hg

private theorem form_residual {w : ℂ} {s : ℝ} (h : bond a b) (hg : Agrees (vec a b) w s)
    (X : Config ℝ) (minus : Bool) :
    ‖prescribed X minus a b - evalForm (modelForm w minus) (vec a b)‖ ≤ 64*s := by
  rw [eval_model]
  cases minus
  · exact hg.1
  change ‖edgeFlux X a b - _‖ ≤ _
  rw [edgeFlux_bond X h]
  exact hg.2

def residual (X : Config ℝ) (minus : Bool) (u : ℂ) (a b : Pt) :=
  ‖prescribed X minus a b - evalForm (modelForm u minus) (vec a b)‖

/-- All three directed values use the phase of the first side. -/
theorem residuals (hg : GoodTriple X a b c) (minus : Bool) :
    let w := asComplex (sixth (csub b a))
    let s := 64*Real.sqrt (strain (a,b,c))
    residual X minus w a b ≤ s ∧ residual X minus w b c ≤ s ∧ residual X minus w c a ≤ s := by
  obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := hg
  have hd : dev (vec a b)^2 + dev (vec b c)^2 + dev (vec c a)^2 ≤
      5 * Real.sqrt (strain (a,b,c))^2 := by
    rw [Real.sq_sqrt (strain_nonneg _)]
    simp only [vec,strain]
    linarith only [bond_dev h₁,bond_dev h₂,bond_dev h₃]
  obtain ⟨hu,hv⟩ := coherent (vec_sum a b c) (band h₁).1 (band h₂).1 (Real.sqrt_nonneg _) hd
  have hh : vec a b + vec c a + vec b c = 0 := by rw [add_right_comm,vec_sum]
  have hw := (coherent hh (band h₁).1 (band h₃).1
    (Real.sqrt_nonneg (strain (a,b,c))) (by rwa [add_right_comm])).2
  rw [← phase_vec]
  exact ⟨form_residual h₁ hu X minus,form_residual h₂ hv X minus,form_residual h₃ hw X minus⟩

open scoped ComplexConjugate

theorem edgeFlux_residual (hg : GoodTriple X a b c) :
    let w := asComplex (sixth (csub b a))
    let s := 64*Real.sqrt (strain (a,b,c))
    ‖edgeFlux X a b - w*conj (vec a b)‖ ≤ s ∧
    ‖edgeFlux X b c - w*conj (vec b c)‖ ≤ s ∧
    ‖edgeFlux X c a - w*conj (vec c a)‖ ≤ s := by
  simpa only [residual,eval_model,prescribed,if_true] using residuals hg true

/-- The fitted covectors agree up to a square-root strain error with
the two coordinate forms built from the actual sixth-power label.
The product norm on the two complex coefficients is the maximum norm. -/
theorem localForm_error (hg : GoodTriple X a b c) (minus : Bool) :
    ‖localForm X minus a b c - modelForm (asComplex (sixth (csub b a))) minus‖ ≤
      180*Real.sqrt (strain (a,b,c)) := by
  have hj := good_jac hg
  obtain ⟨hu,hv,_⟩ := residuals hg minus
  obtain ⟨_,_,_,_,h₁,h₂,_⟩ := hg
  exact fit_error _ (Real.sqrt_nonneg _) hj (band h₁).1.2 (band h₂).1.2 hu hv

end PlanarLJ.Cap.Push
