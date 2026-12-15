import WindowAudit.Basic
import Mathlib.Tactic.LinearCombination

/-! Algebra in the localization and the pointwise curl calculation (§4).
    The row bound, spacing, and continuum BV arguments remain separate. -/

noncomputable section
open Finset
namespace WindowAudit

theorem ordered_swap {α : Type*} (I : Finset α) (K : α → α → ℝ) (f : α → ℝ)
    (h : ∀ x ∈ I, ∀ y ∈ I, K x y = K y x) :
    (∑ x ∈ I, ∑ y ∈ I, K x y * (f y)^2) =
     ∑ x ∈ I, ∑ y ∈ I, K x y * (f x)^2 := by
  rw [sum_comm]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [h y hy x hx]

theorem square_polarization {α : Type*} (I : Finset α) (K : α → α → ℝ) (f : α → ℝ)
    (h : ∀ x ∈ I, ∀ y ∈ I, K x y = K y x) :
    (∑ x ∈ I, ∑ y ∈ I, K x y * (f x)^2) =
     (∑ x ∈ I, ∑ y ∈ I, K x y * f x * f y) +
       (∑ x ∈ I, ∑ y ∈ I, K x y * (f x-f y)^2)/2 := by
  have hpair : (∑ x ∈ I, ∑ y ∈ I, K x y * (f x-f y)^2) =
      ∑ x ∈ I, ∑ y ∈ I, (K x y * (f x)^2 + K x y * (f y)^2 -
        2*(K x y * f x * f y)) :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hpair
  rw [ordered_swap I K f h] at hpair
  linarith only [hpair]

theorem row_polarization_error {α : Type*} (I : Finset α)
    (K : α → α → ℝ) (f : α → ℝ) (d : α → α → ℝ)
    {C L ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ x ∈ I, ∀ y ∈ I, K x y = K y x)
    (hpos : 0 ≤ ∑ x ∈ I, ∑ y ∈ I, K x y * f x * f y)
    (rows : ∀ x ∈ I, (∑ y ∈ I, |K x y| * d x y ^ 2) ≤ C)
    (lip : ∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ ε*L*d x y) :
    -(ε^3*L^2*I.card*C)/4 ≤ ε/2*(∑ x ∈ I, ∑ y ∈ I, K x y * (f x)^2) := by
  have hb : -(ε^2*L^2*I.card*C) ≤ ∑ x ∈ I, ∑ y ∈ I, K x y * (f x-f y)^2 := by
    rw [neg_le]
    simp only [← sum_neg_distrib]
    calc
      _ ≤ ∑ _x ∈ I, ε^2*L^2*C := by
        refine sum_le_sum fun x hx => ?_
        have hrow := mul_le_mul_of_nonneg_left (rows x hx) (sq_nonneg (ε*L))
        rw [mul_pow,mul_sum] at hrow
        refine le_trans ?_ hrow
        refine sum_le_sum fun y hy => ?_
        have h1 := mul_le_mul_of_nonneg_right (neg_le_abs (K x y)) (sq_nonneg (f x-f y))
        rw [neg_mul] at h1
        have h2 := pow_le_pow_left₀ (abs_nonneg _) (lip x hx y hy) 2
        rw [sq_abs] at h2
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq (by ring))
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  rw [square_polarization I K f h]
  linarith only [mul_le_mul_of_nonneg_left hb he,mul_nonneg he hpos]

theorem curl_square (a b u v : ℝ) :
    (b*u-a*v)^2 + (-a*u-b*v)^2 =
    (a*u)^2+(b*u)^2+(a*v)^2+(b*v)^2 := by ring

theorem cross_term_zero (a b x y : ℝ) (h : a^2 + b^2 = 1)
    (p : a*(a*x+b*y) = 0) (q : b*(a*x+b*y) = 0) :
    a*x+b*y=0 := by
  linear_combination a * p + b * q - (a*x+b*y) * h

theorem diffuse_tangent (a b x y : ℝ) (h : a^2 + b^2 = 1) (ht : a*x+b*y=0) :
    x = (-b)*(-b*x+a*y) ∧ y = a*(-b*x+a*y) := by
  constructor
  · linear_combination a * ht - x * h
  · linear_combination b * ht - y * h

theorem two_incidences {g b w X Y : ℝ} (c : g+b ≤ 2*w)
    (h1 : X ≤ 3*g) (h2 : Y ≤ 3*b) : X+Y ≤ 6*w := by linarith

end WindowAudit
