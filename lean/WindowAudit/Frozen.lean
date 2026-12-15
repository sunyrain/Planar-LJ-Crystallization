import WindowAudit.Basic
import Mathlib.Tactic.LinearCombination

/-! Finite reflection algebra for E.3. An orbit has total occupancy m and
    signed occupancy s. Positive s denotes the side containing the candidate
    site x. The two weights A and B correspond to same and opposite sides.
    The geometric construction of the orbits is not assumed formalized. -/

noncomputable section
open Finset
namespace WindowAudit

theorem orbit_attraction (a b c d A B : ℝ) :
    A * (a*c+b*d) + B * (a*d+b*c) =
    ((A+B)*(a+b)*(c+d)+(A-B)*(a-b)*(c-d))/2 := by ring

def reflectionGain {ι : Type*} (I : Finset ι) (J : ι → ι → ℝ) (s : ι → ℝ) :=
  ∑ i ∈ I, ∑ j ∈ I, J i j * (|s i| * |s j| - s i * s j)

theorem reflection_nonneg {v w k : ℝ} (hk : 0 ≤ k) :
    0 ≤ k * (|v| * |w|-v*w) := by
  rw [← abs_mul]
  exact mul_nonneg hk (sub_nonneg.mpr (le_abs_self _))

theorem reflection_alignment {ι : Type*} {I : Finset ι} {J : ι → ι → ℝ} {s : ι → ℝ}
    (hJ : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ J i j)
    (strict : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 0 < J i j)
    (optimal : reflectionGain I J s ≤ 0)
    {i : ι} (hi : i ∈ I) (hp : 0 < s i) :
    ∀ j ∈ I, 0 ≤ s j := by
  intro j hj
  by_contra! hn
  have hne : i ≠ j := by
    intro h
    subst j
    linarith
  have hpos : 0 < J i j * (|s i| * |s j|-s i*s j) := by
    rw [abs_of_pos hp,abs_of_neg hn]
    apply mul_pos (strict i hi j hj hne)
    linarith only [mul_neg_of_pos_of_neg hp hn]
  have h1 : J i j * (|s i| * |s j|-s i*s j) ≤
      ∑ k ∈ I, J i k * (|s i| * |s k|-s i*s k) :=
    single_le_sum (f:=fun k => J i k * (|s i| * |s k|-s i*s k))
      (fun k hk => reflection_nonneg (hJ i hi k hk)) hj
  have h2 : (∑ k ∈ I, J i k * (|s i| * |s k|-s i*s k)) ≤ reflectionGain I J s :=
    single_le_sum (f:=fun x => ∑ y ∈ I, J x y * (|s x| * |s y|-s x*s y))
      (fun x hx => sum_nonneg (fun y hy => reflection_nonneg (hJ x hx y hy))) hi
  exact hpos.not_ge (h1.trans (h2.trans optimal))

/-- At the bisector of x and x-e, all orbit heights h_i are positive.
    The weighted sum is the total signed displacement from that line.
    A nonpositive sum precludes an occupied x with a missing mate. -/
theorem reflection_step {ι : Type*} {I : Finset ι} {J : ι → ι → ℝ} {s h : ι → ℝ}
    (hJ : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ J i j)
    (strict : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 0 < J i j)
    (optimal : reflectionGain I J s ≤ 0)
    (height : ∀ i ∈ I, 0 < h i) (centroid : (∑ i ∈ I, h i * s i) ≤ 0) :
    ∀ i ∈ I, s i ≤ 0 := by
  intro i hi
  by_contra! hp
  have hs := reflection_alignment hJ strict optimal hi hp
  have hle := single_le_sum (f:=fun k => h k * s k)
    (fun k hk => mul_nonneg (height k hk).le (hs k hk)) hi
  exact (mul_pos (height i hi) hp).not_ge (hle.trans centroid)

theorem cone_step {k l : ℕ} {t u : ℝ} (hk : 0 < k) (hl : l ≤ k)
    (ht : -(1:ℝ)/2 ≤ t) (hu : 0 ≤ u) :
    1/2 ≤ u + k + l*t := by
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (l:ℝ) ≤ k := by exact_mod_cast hl
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg l)]

/-- The predicates record membership of y + k e + l f. The two closure rules
    are (E6a) with u and v the projections of y-c, and t the scalar product. -/
theorem cone_fill (A : ℕ → ℕ → Prop) {t u v : ℝ}
    (ht : -(1:ℝ)/2 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (se : ∀ k l : ℕ, A (k+1) l → 1/2 ≤ u + (k+1:ℕ) + l*t → A k l)
    (sf : ∀ k l : ℕ, A k (l+1) → 1/2 ≤ v + (l+1:ℕ) + k*t → A k l)
    (k l : ℕ) (h : A k l) : A 0 0 := by
  induction k generalizing l with
  | zero =>
    induction l with
    | zero => exact h
    | succ l ih => exact ih (sf 0 l h (cone_step (by omega) (by omega) ht hv))
  | succ k ih =>
    induction l with
    | zero => exact ih 0 (se k 0 h (cone_step (by omega) (by omega) ht hu))
    | succ l ih' =>
      by_cases hle : l+1 ≤ k+1
      · exact ih (l+1) (se k (l+1) h (cone_step (by omega) hle ht hu))
      · exact ih' (sf (k+1) l h (cone_step (by omega) (by omega) ht hv))

theorem frozen_support_gap {α p a area q deriv : ℝ}
    (ha : 0 < a) (hid : q = area - α*p + α^2*a) (hs : q ≤ -3/8*deriv) :
    3/8*deriv + a*(α-p/(2*a))^2 ≤ p^2/(4*a)-area := by
  have he : a*(α-p/(2*a))^2 = α^2*a - α*p + p^2/(4*a) := by
    field_simp
    ring
  linarith

end WindowAudit
