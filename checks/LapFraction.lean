import LapRecurrence
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Laplace

variable {t : ℝ} {a : BallR}

/-- R is the quotient of adjacent moments with a harmless convention
when the denominator vanishes. Only 0 ≤ R ≤ 1 enters at the last level. -/
def R (p : ℤ) (m : ℕ) (t : ℝ) := L p (m+1) t / L p m t

theorem R_range (p : ℤ) (m : ℕ) (ht : 0 < t) :
    R p m t ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (nonneg _ _ _) (nonneg _ _ _),?_⟩
  rcases (nonneg p m t).eq_or_lt with h|h
  · simp [R,← h]
  exact (div_le_one h).mpr (decreases p m ht)

theorem R_mul (p : ℤ) (m : ℕ) (ht : 0 < t) : R p m t * L p m t = L p (m+1) t := by
  rcases (nonneg p m t).eq_or_lt with h|h
  · have hz := (decreases p m ht).trans h.symm.le
    rw [← h,mul_zero,le_antisymm hz (nonneg _ _ _)]
  exact div_mul_cancel₀ _ h.ne'

def denom (p : ℤ) (m : ℕ) (t r : ℝ) := t+p+2+2*m - ((p:ℝ)+2+m)*r

theorem den_pos {p : ℤ} (hp : -1 ≤ p) (m : ℕ) (ht : 0 < t) :
    0 < denom p m t (R p m t) := by
  have hp' : (-1:ℝ) ≤ p := by exact_mod_cast hp
  unfold denom
  linarith only [mul_le_mul_of_nonneg_left (R_range p m ht).2
    (show 0 ≤ (p:ℝ)+2+m by linarith [Nat.cast_nonneg (α := ℝ) m]),
    ht,Nat.cast_nonneg (α := ℝ) m]

theorem L_pos (p : ℤ) (m : ℕ) (ht : 0 < t) : 0 < L p m t := by
  induction m with
  | zero =>
    have he := cf_start p ht
    exact lt_of_le_of_ne (nonneg _ _ _) (by
      intro hz
      have h1 := (decreases p 0 ht).trans hz.symm.le
      rw [← hz,le_antisymm h1 (nonneg p 1 _),mul_zero,mul_zero,sub_zero] at he
      exact (Real.exp_pos _).ne he)
  | succ m ih =>
    have he := cf_step p m ht
    have hq : 0 < (m+1:ℝ)*L p m t := mul_pos (by positivity) ih
    exact lt_of_le_of_ne (nonneg _ _ _) (by
      intro hz
      have h1 := (decreases p (m+1) ht).trans hz.symm.le
      rw [← hz,le_antisymm h1 (nonneg p (m+2) _),mul_zero,mul_zero,sub_zero] at he
      exact hq.ne he)

theorem R_step {p : ℤ} (hp : -1 ≤ p) (m : ℕ) (ht : 0 < t) :
    R p m t = (m+1:ℝ) / denom p (m+1) t (R p (m+1) t) := by
  rw [eq_div_iff (den_pos hp _ ht).ne']
  apply mul_right_cancel₀ (L_pos p m ht).ne'
  rw [mul_right_comm,R_mul p m ht,denom,Nat.cast_succ]
  have hh := R_mul p (m+1) ht
  have he := cf_step p m ht
  rw [← hh] at he
  linarith only [he]

theorem M_inv {p : ℤ} (hp : -1 ≤ p) (ht : 0 < t) :
    M p t = (denom p 0 t (R p 0 t))⁻¹ := by
  rw [← one_div,eq_div_iff (den_pos hp _ ht).ne',M,J,mul_assoc]
  have he : L p 0 t * denom p 0 t (R p 0 t) = Real.exp (-t) := by
    have h := cf_start p ht
    rw [← R_mul p 0 ht] at h
    simp only [denom,Nat.cast_zero,mul_zero,add_zero]
    linarith only [h]
  rw [he,Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos _).ne']

def denomB (p : ℤ) (m : ℕ) (a r : BallR) :=
  (a.add (BallR.exactInt (p+2+2*m))).sub ((BallR.exactInt (p+2+m)).mul r)

def it (p : ℤ) (a : BallR) : ℕ → ℕ → Bool × BallR
  | 0,_ => (true,⟨5*10^49,5*10^49⟩)
  | k+1,m =>
    let s := it p a k (m+1)
    let d := denomB p (m+1) a s.2
    (s.1 && d.apart,(BallR.constant (m+1)).div d)

def fraction (p : ℤ) (a : BallR) (depth : ℕ) :=
  let s := it p a depth 0
  let d := denomB p 0 a s.2
  (s.1 && d.apart,d.inv)

theorem denom_ok (p : ℤ) (m : ℕ) (h : a.Holds t) {b : BallR} {r : ℝ} (hr : b.Holds r) :
    (denomB p m a b).Holds (denom p m t r) := by
  have he := (h.add (BallR.int (p+2+2*m))).sub ((BallR.int (p+2+m)).mul hr)
  unfold denom
  push_cast at he
  simpa only [denomB,add_assoc] using he

theorem it_ok {p : ℤ} (hp : -1 ≤ p) (ht : 0 < t) (h : a.Holds t) (depth m : ℕ)
    (he : (it p a depth m).1 = true) : (it p a depth m).2.Holds (R p m t) := by
  induction depth generalizing m with
  | zero =>
    have hh := R_range p m ht
    norm_num [it,BallR.Holds,BallR.scale,abs_le]
    constructor <;> linarith only [hh.1,hh.2]
  | succ k ih =>
    rw [it] at he ⊢
    obtain ⟨hs,hd⟩ := Bool.and_eq_true_iff.mp he
    rw [R_step hp m ht,← Nat.cast_succ]
    exact (BallR.nat (m+1)).div (denom_ok p _ h (ih _ hs)) hd

theorem fraction_ok {p : ℤ} (hp : -1 ≤ p) (ht : 0 < t) (h : a.Holds t) (depth : ℕ)
    (he : (fraction p a depth).1 = true) : (fraction p a depth).2.Holds (M p t) := by
  rw [fraction] at he ⊢
  obtain ⟨hs,hd⟩ := Bool.and_eq_true_iff.mp he
  rw [M_inv hp ht]
  exact (denom_ok p _ h (it_ok hp ht h depth _ hs)).inv hd

end Laplace

end Interpolation

end PlanarLJ.Spectral
