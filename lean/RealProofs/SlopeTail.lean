import GridBridge
import LJ.Equation20
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

/-- Coefficient squares have a stronger inscribed radius than the bound
by the smallest eigenvalue of the Gram matrix alone. -/
theorem shell_quadratic {B : Bulk ℝ} (hb : B.correct) {k : ℕ} {p : Pt}
    (hp : p ∈ shell B.b k) : 3*((k:ℝ)+1)^2 ≤ 4*norm2 p := by
  simp only [shell,List.mem_append,List.mem_map,natR_real,Nat.cast_add,Nat.cast_one] at hp
  rcases hp with (((⟨y,_,rfl⟩|⟨y,_,rfl⟩)|⟨x,_,rfl⟩)|⟨x,_,rfl⟩)
  · rw [triMetric hb.2.1]
    nlinarith [sq_nonneg ((k:ℝ)+1+2*y)]
  · rw [triMetric hb.2.1]
    nlinarith [sq_nonneg (-((k:ℝ)+1)+2*y)]
  · rw [triMetric hb.2.1]
    nlinarith [sq_nonneg ((k:ℝ)+1+2*x)]
  · rw [triMetric hb.2.1]
    nlinarith [sq_nonneg (-((k:ℝ)+1)+2*x)]

theorem unit_dot {ν : Pt} (hu : unit ν) (p : Pt) :
    |dot p ν| ≤ Real.sqrt (norm2 p) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have he : (dot p ν)^2 + (cross p ν)^2 = norm2 p * norm2 ν := by
    simp only [dot,cross,norm2]
    ring
  rw [show norm2 ν = 1 from hu,mul_one] at he
  linarith [sq_nonneg (cross p ν)]

private theorem shell_term {B : Bulk ℝ} (hb : B.correct) {ν : Pt}
    (hu : unit ν) {k : ℕ} (hk : 1 ≤ k) (p : Pt) (hp : p ∈ shell B.b k) :
    ((k:ℝ)+1)^5 * directionalMoment B ν p ≤ 9/2 := by
  let t := (k:ℝ)+1
  let r := Real.sqrt (norm2 p)
  have ht : 2 ≤ t := by unfold t; linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = norm2 p := Real.sq_sqrt (normNonnegative _)
  have h1 : 3*t^2 ≤ 4*norm2 p := shell_quadratic hb hp
  have h2 : 1 ≤ norm2 p := by nlinarith
  have h3 : t ≤ 29/25 * r := by nlinarith
  have h4 : 1000*r^6 * frozenWeight B p ≤ 2122 := by
    rw [show r^6 = (norm2 p)^3 by rw [← hr2]; ring]
    exact (frozenWeightBounds hb h2).2
  have hn : 0 ≤ frozenWeight B p := weightNonneg B p
  calc
    _ ≤ (29/25 * r)^5 * (r * frozenWeight B p) := by
      rw [directionalMoment,abs_modR]
      exact mul_le_mul (pow_le_pow_left₀ (by linarith : 0 ≤ t) h3 5)
        (mul_le_mul_of_nonneg_right (unit_dot hu _) hn) (by positivity) (by positivity)
    _ ≤ 9/2 := by linarith only [h4]

private theorem tail_step {t a : ℝ} (ht : 0 < t)
    (ha : (t+1)^5*a ≤ 9/2*(8*(t+1))) :
    a+12/(t+1)^3 ≤ 12/t^3 := by
  have ha' : a ≤ 36/(t+1)^4 := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ (by positivity : 0 < t+1)
    linarith
  apply le_trans (add_le_add_right ha' _)
  field_simp
  nlinarith [sq_nonneg t, pow_pos ht 3]

/-- Uniform error estimate for any coefficient cutoff k ≥ 1. -/
theorem wedge_tail {B : Bulk ℝ} (hb : B.correct) {ν : Pt}
    (hu : unit ν) {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    boxSum B.b (directionalMoment B ν) n + 12/(n:ℝ)^3 ≤
      boxSum B.b (directionalMoment B ν) k + 12/(k:ℝ)^3 := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    have h1 := sumUpperScaled (shell B.b n) (directionalMoment B ν)
      (((n:ℝ)+1)^5) (9/2) (shell_term hb hu (hk.trans h))
    rw [shellLength,natR_real] at h1
    push_cast at h1
    have h2 := tail_step (show (0:ℝ) < n by exact_mod_cast (hk.trans h : 1 ≤ n)) h1
    have he : boxSum B.b (directionalMoment B ν) (n+1) =
        vsum (shell B.b n) (directionalMoment B ν) + boxSum B.b (directionalMoment B ν) n := by
      rw [boxSum,latticeBox,appendSum,boxSum]
    rw [he,Nat.cast_succ]
    linarith

end PlanarLJ.RealCheck
