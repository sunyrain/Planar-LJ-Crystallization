import NumArithmetic
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

structure BallC where
  re : BallR
  im : BallR
  deriving DecidableEq

namespace BallC

structure Holds (a : BallC) (z : ℂ) : Prop where
  re : a.re.Holds z.re
  im : a.im.Holds z.im

def real (x : BallR) : BallC := ⟨x,BallR.constant 0⟩
def zero : BallC := real (BallR.constant 0)
def one : BallC := real (BallR.constant 1)
def I : BallC := ⟨BallR.constant 0,BallR.constant 1⟩
def add (a b : BallC) : BallC := ⟨a.re.add b.re,a.im.add b.im⟩
def neg (a : BallC) : BallC := ⟨a.re.neg,a.im.neg⟩
def sub (a b : BallC) := a.add b.neg
def mul (a b : BallC) : BallC :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im),(a.re.mul b.im).add (a.im.mul b.re)⟩
def smul (x : BallR) (a : BallC) : BallC := ⟨x.mul a.re,x.mul a.im⟩
def divNat (a : BallC) (n : ℕ) : BallC := ⟨a.re.divNat n,a.im.divNat n⟩
def normSq (a : BallC) := (a.re.mul a.re).add (a.im.mul a.im)
def inv (a : BallC) : BallC := ⟨a.re.div a.normSq,a.im.neg.div a.normSq⟩
def div (a b : BallC) := a.mul b.inv
def widen (a : BallC) (r : ℕ) : BallC := ⟨a.re.widen r,a.im.widen r⟩
def inside (a b : BallC) := a.re.inside b.re && a.im.inside b.im
def mag (a : BallC) := a.re.mag + a.im.mag
def power (a : BallC) : ℕ → BallC
  | 0 => one
  | j+1 => (power a j).mul a

variable {a b : BallC} {x y : ℂ}

theorem ofReal {v : BallR} {t : ℝ} (h : v.Holds t) : (real v).Holds t :=
  ⟨h,BallR.zero⟩

theorem has_zero : zero.Holds 0 := ⟨BallR.zero,BallR.zero⟩
theorem has_one : one.Holds 1 := ⟨BallR.one,BallR.zero⟩
theorem has_I : I.Holds Complex.I := ⟨BallR.zero,BallR.one⟩

theorem Holds.add (h : a.Holds x) (k : b.Holds y) : (a.add b).Holds (x+y) :=
  ⟨h.re.add k.re,h.im.add k.im⟩

theorem Holds.neg (h : a.Holds x) : a.neg.Holds (-x) := ⟨h.re.neg,h.im.neg⟩

theorem Holds.sub (h : a.Holds x) (k : b.Holds y) : (a.sub b).Holds (x-y) := h.add k.neg

theorem Holds.mul (h : a.Holds x) (k : b.Holds y) : (a.mul b).Holds (x*y) :=
  ⟨(h.re.mul k.re).sub (h.im.mul k.im),(h.re.mul k.im).add (h.im.mul k.re)⟩

theorem Holds.smul (h : a.Holds x) {v : BallR} {t : ℝ} (k : v.Holds t) :
    (smul v a).Holds (t*x) := by
  constructor
  · rw [Complex.re_ofReal_mul]; exact k.mul h.re
  rw [Complex.im_ofReal_mul]; exact k.mul h.im

theorem Holds.divNat (h : a.Holds x) {n : ℕ} (hn : 0 < n) :
    (a.divNat n).Holds (x/n) := by
  have e : x/(n:ℂ) = ↑((n:ℝ)⁻¹)*x := by simp [div_eq_mul_inv,mul_comm]
  rw [e]
  constructor
  · rw [Complex.re_ofReal_mul,inv_mul_eq_div]; exact h.re.divNat hn
  rw [Complex.im_ofReal_mul,inv_mul_eq_div]; exact h.im.divNat hn

theorem Holds.normSq (h : a.Holds x) : a.normSq.Holds (Complex.normSq x) :=
  (h.re.mul h.re).add (h.im.mul h.im)

theorem Holds.inv (h : a.Holds x) (he : a.normSq.apart = true) : a.inv.Holds x⁻¹ := by
  constructor
  · rw [Complex.inv_re]; exact h.re.div h.normSq he
  rw [Complex.inv_im]; exact h.im.neg.div h.normSq he

theorem Holds.div (h : a.Holds x) (k : b.Holds y) (he : b.normSq.apart = true) :
    (a.div b).Holds (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul (k.inv he)

theorem Holds.expand (h : a.Holds x) {r : ℕ} (he : ‖y-x‖ * BallR.scale ≤ r) :
    (a.widen r).Holds y := by
  refine ⟨h.re.expand ?_,h.im.expand ?_⟩
  · simpa only [Complex.sub_re] using (mul_le_mul_of_nonneg_right
      (Complex.abs_re_le_norm (y-x)) BallR.positive.le).trans he
  simpa only [Complex.sub_im] using (mul_le_mul_of_nonneg_right
    (Complex.abs_im_le_norm (y-x)) BallR.positive.le).trans he

theorem Holds.cover (h : a.Holds x) (he : a.inside b = true) : b.Holds x :=
  ⟨h.re.cover (Bool.and_eq_true_iff.mp he).1,h.im.cover (Bool.and_eq_true_iff.mp he).2⟩

theorem Holds.magnitude (h : a.Holds x) : ‖x‖ * BallR.scale ≤ a.mag := by
  apply (mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im _) BallR.positive.le).trans
  rw [add_mul,mag,Nat.cast_add]
  exact add_le_add h.re.magnitude h.im.magnitude

theorem Holds.power (h : a.Holds x) (n : ℕ) : (a.power n).Holds (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact has_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

end BallC

end Interpolation

end PlanarLJ.Spectral
