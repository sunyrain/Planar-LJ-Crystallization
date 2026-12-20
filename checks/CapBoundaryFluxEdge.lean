import CapCountBase
import CapStokesChart
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count

open Smooth Push Metric
open scoped ContDiff
open Classical

open Stokes

variable {f : Pt → ℝ} {a b : Pt} {δ : ℝ}

private def pathAt (a b : Pt) (t : ℝ) := a + t • (b-a)

private theorem path_error (hf : Test f) (hd : 0 < δ)
    {s : Set Pt} (hs : Convex ℝ s) (ha : a ∈ s) (hb : b ∈ s)
    {D : Pt →L[ℝ] ℝ} (hD : ∀ x ∈ s, ‖fderiv ℝ f x-D‖ ≤ δ)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |f (pathAt a b t)-f a-D (t • (b-a))| ≤ δ*dist a b := by
  have h := hs.norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ => hf.differentiable x) hD ha (hs.add_smul_sub_mem ha hb ht)
  rw [add_sub_cancel_left,Real.norm_eq_abs,norm_smul,Real.norm_of_nonneg ht.1,
    ← dist_eq_norm,dist_comm b a] at h
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left dist_nonneg ht.2) hd.le)

private theorem edge_error (hf : Test f) (hd : 0 < δ)
    {s : Set Pt} (hs : Convex ℝ s) (ha : a ∈ s) (hb : b ∈ s)
    {D : Pt →L[ℝ] ℝ} (hD : ∀ x ∈ s, ‖fderiv ℝ f x-D‖ ≤ δ) :
    |edgeAvg f a b - (f a + f b)/2| ≤ δ*dist a b := by
  let r := δ * dist a b
  have ht (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) 1) :
      ‖(f (pathAt a b t)+f (pathAt b a t))-(f a+f b)‖ ≤ 2*r := by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hu : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    have h₁ := path_error hf hd hs ha hb hD t hu
    have h₂ := path_error hf hd hs hb ha hD t hu
    rw [dist_comm b a,← neg_sub b a,smul_neg,map_neg] at h₂
    rw [Real.norm_eq_abs,abs_le]
    unfold r
    rw [abs_le] at h₁ h₂
    constructor <;> linarith only [h₁,h₂]
  have hi (u v : Pt) : IntervalIntegrable (fun t => f (pathAt u v t)) volume (0:ℝ) 1 :=
    (hf.smooth.continuous.comp (show Continuous (pathAt u v) from by
      unfold pathAt; fun_prop)).intervalIntegrable _ _
  have he := intervalIntegral.norm_integral_le_of_norm_le_const ht
  rw [intervalIntegral.integral_sub ((hi a b).add (hi b a)) intervalIntegrable_const,
    intervalIntegral.integral_add (hi a b) (hi b a),
    intervalIntegral.integral_const,sub_zero,abs_one,mul_one,one_smul,Real.norm_eq_abs] at he
  change |edgeAvg f a b + edgeAvg f b a - (f a + f b)| ≤ 2 * (δ * dist a b) at he
  rw [edgeAvg_rev f a b,abs_le] at he
  rw [abs_le]
  constructor <;> linarith only [he]

/-- Cancellation of the linear part gives a uniform little-o of edge
length error, without estimating the number of exposed edges. -/
theorem trapezoid (hf : Test f) (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ a b : Pt, dist a b < r →
      |edgeAvg f a b - (f a + f b)/2| ≤ δ*dist a b := by
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuous_iff.mp
    ((hf.cpt.fderiv ℝ).uniformContinuous_of_continuous
      (hf.smooth.continuous_fderiv (by simp))) δ hd
  refine ⟨r,hr,fun a b hab => ?_⟩
  apply edge_error hf hd (convex_closedBall a (dist a b)) (mem_closedBall_self dist_nonneg)
    (mem_closedBall'.mpr le_rfl) (D := fderiv ℝ f a)
  intro x hx
  rw [← dist_eq_norm]
  exact (h ((mem_closedBall.mp hx).trans_lt hab)).le

end PlanarLJ.Cap.Count
