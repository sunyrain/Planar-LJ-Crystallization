import SignStability
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Laplace

/-- The derivatives of a weighted monomial are again weighted moments. -/
def wJ (B : Bulk ℝ) (p : ℤ) : ℕ → ℝ → ℝ
  | 0,s => Real.exp (rate*s) * J p (qScale B*s)
  | j+1,s => rate * wJ B p j s - qScale B * wJ B (p-1) j s

variable {B : Bulk ℝ} {s : ℝ}

theorem wJ_diff (hb : B.correct) (p : ℤ) (j : ℕ) (hs : 0 < s) :
    HasDerivAt (wJ B p j) (wJ B p (j+1) s) s := by
  induction j generalizing p with
  | zero =>
    apply ((((hasDerivAt_id' s).const_mul rate).exp).fun_mul
      (composed_diff hb hs p)).congr_deriv
    rw [wJ,wJ,wJ]
    ring
  | succ n ih =>
    exact ((ih p).const_mul rate).fun_sub ((ih (p-1)).const_mul (qScale B))

theorem wJ_zero (B : Bulk ℝ) (p : ℤ) (s : ℝ) :
    wJ B p 0 s = Real.exp ((rate-qScale B)*s) * M p (qScale B*s) := by
  rw [wJ,M,← mul_assoc,← Real.exp_add,sub_mul,sub_add_cancel]

/-- Forward recurrence for successive derivatives at a centre. All orders
use the same boundary exponential and the same initial moment. -/
theorem wJ_step (hb : B.correct) (p : ℤ) (j : ℕ) (hs : 0 < s) :
    s*wJ B p (j+1) s =
      (rate*s+p+1-j) * wJ B p j s + (j:ℝ) * rate * wJ B p (j-1) s -
      (rate-qScale B)^j * Real.exp ((rate-qScale B)*s) := by
  induction j generalizing s with
  | zero =>
    have h := first (p-1) (mul_pos (qScale_pos hb) hs)
    rw [sub_add_cancel,Int.cast_sub,Int.cast_one] at h
    simp only [wJ,sub_mul rate,sub_eq_add_neg (rate*s),Real.exp_add]
    push_cast
    linear_combination -(Real.exp (rate*s)) * h
  | succ n ih =>
    have hu := (hasDerivAt_id' s).fun_mul (wJ_diff hb p (n+1) hs)
    have hv := (((((hasDerivAt_id' s).const_mul rate).add_const (p:ℝ)).add_const 1).sub_const
      (n:ℝ)).fun_mul (wJ_diff hb p n hs)
    have hw : HasDerivAt (fun u => (n:ℝ)*rate*wJ B p (n-1) u)
        ((n:ℝ)*rate*wJ B p n s) s := by
      cases n
      · simp only [Nat.cast_zero,zero_mul]
        exact hasDerivAt_const _ _
      exact (wJ_diff hb p _ hs).const_mul _
    have he := (((hasDerivAt_id' s).const_mul (rate-qScale B)).exp).const_mul
      ((rate-qScale B)^n)
    have hd := hu.unique (((hv.fun_add hw).fun_sub he).congr_of_eventuallyEq
      ((eventually_gt_nhds hs).mono (fun _ ht => ih ht)))
    rw [pow_succ,Nat.cast_succ,Nat.add_sub_cancel]
    linear_combination hd

end Laplace

end Interpolation

end PlanarLJ.Spectral
