import NumComplex
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace BallC

/-- The running pair is the next term and the partial sum, so each
new degree requires one multiplication and two integer divisions. -/
def terms (a : BallC) : ℕ → BallC × BallC
  | 0 => (one,zero)
  | j+1 =>
    let p := terms a j
    ((p.1.mul a).divNat (j+1),p.2.add p.1)

def squares (a : BallC) : ℕ → BallC
  | 0 => a
  | m+1 => let c := squares a m; c.mul c

def safe (a : BallC) : Bool := decide (a.mag ≤ 512*BallR.scale)

def exp (a : BallC) :=
  squares (((a.divNat 32768).terms 16).2.widen (10^9)) 15

variable {a : BallC} {x : ℂ}

theorem Holds.terms (h : a.Holds x) (n : ℕ) :
    (a.terms n).1.Holds (x^n/n.factorial) ∧
    (a.terms n).2.Holds (∑ j ∈ Finset.range n, x^j/j.factorial) := by
  induction n with
  | zero => simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,Finset.range_zero,
      Finset.sum_empty]; exact ⟨has_one,has_zero⟩
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine ⟨?_,ih.2.add ih.1⟩
    have he : x^(n+1)/(↑(n+1).factorial:ℂ) = (x^n/n.factorial*x)/↑(n+1:ℕ) := by
      rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
      ring
    rw [he]
    exact (ih.1.mul h).divNat (Nat.succ_pos _)

theorem Holds.squares (h : a.Holds x) (m : ℕ) :
    (a.squares m).Holds (x^(2^m)) := by
  induction m with
  | zero => simpa only [pow_zero,pow_one,squares] using h
  | succ n ih =>
    rw [pow_succ,pow_mul,sq]
    exact ih.mul ih

theorem Holds.safe (h : a.Holds x) (he : a.safe = true) : ‖x‖ ≤ 512 := by
  apply le_of_mul_le_mul_right _ BallR.positive
  exact h.magnitude.trans (by exact_mod_cast (show a.mag ≤ 512*BallR.scale from of_decide_eq_true he))

theorem local_exp {x : ℂ} (hx : ‖x‖ ≤ 1/64) :
    ‖Complex.exp x - ∑ j ∈ Finset.range 16, x^j/j.factorial‖ * BallR.scale ≤ (↑(10^9:ℕ):ℝ) := by
  have h := Complex.exp_bound (hx.trans (by norm_num : (1:ℝ)/64 ≤ 1)) (show 0 < 16 by decide)
  apply (mul_le_mul_of_nonneg_right h BallR.positive.le).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hx 16) (by positivity)) BallR.positive.le).trans
  norm_num [BallR.scale,Nat.factorial]

theorem Holds.exp (h : a.Holds x) (hx : ‖x‖ ≤ 512) : a.exp.Holds (Complex.exp x) := by
  let y := x/↑(32768:ℕ)
  have he : Complex.exp x = Complex.exp y ^ (2^15) := by
    rw [← Complex.exp_nat_mul]
    unfold y
    norm_num
    congr 1
    ring
  rw [he]
  have ht : ‖y‖ ≤ 1/64 := by
    rw [show y = x/↑(32768:ℕ) from rfl,norm_div,Complex.norm_natCast]
    norm_num
    linarith
  exact ((((h.divNat (show 0 < 32768 by decide)).terms 16).2.expand (local_exp ht)).squares 15)

theorem Holds.checked (h : a.Holds x) (he : a.safe = true) : a.exp.Holds (Complex.exp x) :=
  h.exp (h.safe he)

end BallC

def BallR.exp (a : BallR) := (BallC.real a).exp.re
def BallR.sin (a : BallR) := (BallC.smul a BallC.I).exp.im
def BallR.cos (a : BallR) := (BallC.smul a BallC.I).exp.re

variable {a : BallR} {x : ℝ}

theorem BallR.Holds.exp (h : a.Holds x) (hx : |x| ≤ 512) : a.exp.Holds (Real.exp x) := by
  simpa only [← Complex.ofReal_exp,Complex.ofReal_re] using
    ((BallC.ofReal h).exp (by simpa using hx)).re

theorem BallR.Holds.circle (h : a.Holds x) (hx : |x| ≤ 512) :
    a.sin.Holds (Real.sin x) ∧ a.cos.Holds (Real.cos x) := by
  have hc := (BallC.has_I.smul h).exp (by simpa [norm_mul] using hx)
  exact ⟨by simpa using hc.im,by simpa using hc.re⟩

end Interpolation

end PlanarLJ.Spectral
