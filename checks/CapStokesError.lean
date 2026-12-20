import CapStokesMesh
import Mathlib.Algebra.QuadraticDiscriminant
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open Smooth

namespace Stokes

open Push

variable {X : Config ℝ} {M : Mesh} {B : Bulk ℝ} {J : KernelData B}
  {a b c : Pt} {f d : Pt → ℝ} {R : ℝ}

theorem loose_wide (hs : Loose X) : Wide X := by
  intro a ha b hb hne
  linarith only [hs a ha b hb hne]

theorem cell_bound (hg : GoodTriple X a b c) (N : ℕ) (p : Pt) :
    volume.real (cell N p (a,b,c)) ≤ scaleN N ^ 2 := by
  rw [cell,openFace_area_eq hg,scaleN,div_pow,one_pow,Real.sq_sqrt (by positivity)]
  obtain ⟨_,_,_,_,h₁,_,h₂⟩ := hg
  have hh := gramDet b c a
  rw [distSymm b a] at hh
  have he := mul_le_mul (show d2 a b ≤ 2 by linarith only [h₁.2])
    (show d2 c a ≤ 2 by linarith only [h₂.2]) (by linarith only [h₂.1]) (by norm_num)
  have ht : turn a b c ≤ 2 := by
    nlinarith only [hh,he,sq_nonneg (sideTest b c a)]
  exact (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ 2*(N:ℝ))).trans_eq (by ring)

/-- Cauchy--Schwarz on one face, including a possible zero area. -/
private theorem cell_cauchy (hg : GoodTriple X a b c) (hf : Integrable f) (hd : Integrable d)
    (h : ∀ x, f x ^ 2 ≤ d x) (N : ℕ) (p : Pt) :
    |∫ x in cell N p (a,b,c), f x| ≤
      scaleN N * √(∫ x in cell N p (a,b,c), d x) := by
  let S := cell N p (a,b,c)
  have hi : 0 ≤ ∫ x in S, d x := integral_nonneg (fun x => (sq_nonneg _).trans (h x))
  have hc (r : ℝ) : 0 ≤ scaleN N ^ 2 * (r*r) +
      (-2 * ∫ x in S, f x) * r + ∫ x in S, d x := by
    have h₁ := (hf.integrableOn (s := S)).const_mul (2*r)
    have h₂ : IntegrableOn (fun _ => r^2) S :=
      integrableOn_const (openFace_finite N p a b c)
    have hm := integral_mono h₁ ((hd.integrableOn (s:=S)).add h₂)
      (show (fun x => 2*r*f x) ≤ (fun x => d x+r^2) from
        fun x => by change 2*r*f x ≤ d x + r^2; nlinarith only [h x,sq_nonneg (f x-r)])
    erw [integral_const_mul,integral_add hd.integrableOn h₂,setIntegral_const,smul_eq_mul] at hm
    linarith only [hm,mul_le_mul_of_nonneg_right
      (show volume.real S ≤ scaleN N^2 from cell_bound hg N p) (sq_nonneg r)]
  have hh := discrim_le_zero hc
  rw [discrim] at hh
  apply le_of_sq_le_sq _ (mul_nonneg (scaleN_nonneg N) (Real.sqrt_nonneg _))
  rw [sq_abs,mul_pow,Real.sq_sqrt hi]
  linarith only [hh]

def modeled (minus : Bool) (N : ℕ) (p : Pt) (f : Pt → ℝ) (t : Triple) : ℂ :=
  moment N p f t (Flux.modelForm (Push.asComplex (sixth (csub t.2.1 t.1))) minus)

private theorem defect (hg : GoodTriple X a b c) (hf : Test f) (hd : Integrable d)
    (h : ∀ x, diff e₁ f x ^ 2 ≤ d x ∧ diff e₂ f x ^ 2 ≤ d x)
    (minus : Bool) (N : ℕ) (p : Pt) :
    ‖modeled minus N p f (a,b,c) - fitted X minus N p f (a,b,c)‖ ≤
      360 * scaleN N * (√(strain (a,b,c)) * √(∫ x in cell N p (a,b,c), d x)) := by
  have hr := localForm_error hg minus
  rw [norm_sub_rev,Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub] at hr
  have h₁ := cell_cauchy hg (hf.partialD e₁).integrable hd (fun x => (h x).1) N p
  have h₂ := cell_cauchy hg (hf.partialD e₂).integrable hd (fun x => (h x).2) N p
  unfold modeled fitted moment
  rw [sub_sub_sub_comm,← mul_sub,← mul_sub]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul h₁ hr.2 (norm_nonneg _)
      (mul_nonneg (scaleN_nonneg _) (Real.sqrt_nonneg _)))
    (mul_le_mul h₂ hr.1 (norm_nonneg _)
      (mul_nonneg (scaleN_nonneg _) (Real.sqrt_nonneg _)))).trans_eq (by ring)

private theorem defect_sum (hs : Loose X) (hf : Test f) (hd : Integrable d)
    (h : ∀ x, diff e₁ f x ^ 2 ≤ d x ∧ diff e₂ f x ^ 2 ≤ d x)
    (minus : Bool) (N : ℕ) (p : Pt) :
    ‖(∑ t ∈ triples X, modeled minus N p f t) - (∑ t ∈ triples X, fitted X minus N p f t)‖ ≤
      360 * scaleN N * (√(∑ t ∈ triples X, strain t) * √(∫ x, d x)) := by
  have hd' (x) := (sq_nonneg _).trans (h x).1
  have hi (t) : 0 ≤ ∫ x in cell N p t, d x := integral_nonneg hd'
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ t ∈ triples X, 360 * scaleN N * (√(strain t) * √(∫ x in cell N p t, d x)) :=
      Finset.sum_le_sum fun _ ht => defect (mem_triples.mp ht).1 hf hd h minus N p
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (scaleN_nonneg N))
      apply (Real.sum_sqrt_mul_sqrt_le (triples X) strain_nonneg hi).trans
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (sum_integral_le (loose_wide hs) N p hd hd')) (Real.sqrt_nonneg _)

/-- The two ideal covector sums are controlled by the same measure
budget and L² error, uniformly over the component of the derivative. -/
theorem modeled_bound (H : M.Valid X) (hp : M.Pointed X) (hn : X.Nodup)
    (hs : Loose X) (hb : B.correct) (hm : Margin J) (hf : Test f)
    (hu : ∀ x, |f x| ≤ R) (hd : Integrable d)
    (h : ∀ x, diff e₁ f x ^ 2 ≤ d x ∧ diff e₂ f x ^ 2 ≤ d x)
    (minus : Bool) (N : ℕ) (p : Pt) :
    ‖∑ t ∈ triples X, modeled minus N p f t‖ ≤
      1200 * (scaleN N * delta B X) * R +
      90 * √(scaleN N ^ 2 * delta B X) * √(∫ x, d x) := by
  have hp' := strain_cost H hp hn hs hb hm
  have hs' : 0 ≤ ∑ t ∈ triples X, strain t := Finset.sum_nonneg fun _ _ => strain_nonneg _
  have hv : 4 * √(∑ t ∈ triples X, strain t) ≤ √(delta B X) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt hs']
    linarith only [hp',hs']
  have he := fitted_bound H hp hn hs hb hm hf hu minus N p
  have hd' := defect_sum hs hf hd h minus N p
  have hh := norm_add_le (∑ t ∈ triples X, fitted X minus N p f t)
    ((∑ t ∈ triples X, modeled minus N p f t) - (∑ t ∈ triples X, fitted X minus N p f t))
  rw [add_sub_cancel] at hh
  apply hh.trans
  refine add_le_add he (hd'.trans ?_)
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (scaleN_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_right hv
    (mul_nonneg (scaleN_nonneg N) (Real.sqrt_nonneg (∫ x, d x)))]

end Stokes

end PlanarLJ.Cap
