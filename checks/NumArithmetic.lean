import NumBall
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace BallR

def mul (a b : BallR) : BallR :=
  ⟨a.c*b.c/scale,(a.r*b.mag + a.c.natAbs*b.r)/scale + 2⟩
def divNat (a : BallR) (n : ℕ) : BallR := ⟨a.c/n,a.r/n+2⟩
def smul (n : ℕ) (a : BallR) : BallR := ⟨n*a.c,n*a.r⟩
def inv (a : BallR) : BallR :=
  let z := (scale:ℤ)^2 / a.c
  ⟨z,(z.natAbs*a.r+a.c.natAbs)/(a.c.natAbs-a.r)+1⟩
def div (a b : BallR) := a.mul b.inv
def apart (a : BallR) : Bool := decide (a.r < a.c.natAbs)

theorem round (a b : ℤ) (hb : b ≠ 0) : |(a:ℝ) - ↑(a/b) * (b:ℝ)| ≤ b.natAbs := by
  have h : a - a/b*b = a%b := by linarith [Int.emod_add_mul_ediv a b]
  rw [← Int.cast_mul,← Int.cast_sub,h,abs_of_nonneg (Int.cast_nonneg.mpr (Int.emod_nonneg a hb))]
  simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr (Int.emod_lt a hb).le

theorem divide_round {a : ℤ} {n t : ℕ} {x : ℝ} (hn : 0 < n) (h : |x*n-a| ≤ t) :
    |x-↑(a/n)| ≤ (↑(t/n):ℝ)+2 := by
  have hr := round a n (by positivity)
  rw [Int.natAbs_natCast,Int.cast_natCast] at hr
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n by positivity)
  rw [← abs_of_pos (show (0:ℝ) < n by positivity),← abs_mul,abs_of_pos (show (0:ℝ) < n by positivity),
    sub_mul,show x*n-↑(a/(n:ℤ))*(n:ℝ) = (x*n-a)+(a-↑(a/(n:ℤ))*(n:ℝ)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h hr).trans (by linarith [(floor_bounds t hn).2]))

variable {a b : BallR} {x y : ℝ}

theorem Holds.mul (h : a.Holds x) (k : b.Holds y) : (a.mul b).Holds (x*y) := by
  simp only [Holds,BallR.mul,Nat.cast_add,Nat.cast_ofNat]
  apply divide_round (by norm_num [scale])
  rw [Int.cast_mul,show x*y*scale*scale-a.c*b.c =
    (x*scale-a.c)*(y*scale)+(a.c:ℝ)*(y*scale-b.c) by ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,Nat.cast_add,Nat.cast_mul,Int.cast_natAbs,Int.cast_abs,
    abs_of_pos positive]
  exact add_le_add (mul_le_mul h k.magnitude (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left k (abs_nonneg _))

theorem Holds.divNat (h : a.Holds x) {n : ℕ} (hn : 0 < n) : (a.divNat n).Holds (x/n) := by
  simp only [Holds,BallR.divNat,Nat.cast_add,Nat.cast_ofNat]
  apply divide_round hn
  rwa [mul_right_comm,div_mul_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)]

theorem Holds.smul (h : a.Holds x) (n : ℕ) : (a.smul n).Holds (n*x) := by
  simp only [Holds,BallR.smul,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_assoc,← mul_sub,
    abs_mul,abs_of_nonneg (show (0:ℝ) ≤ n by positivity)]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem Holds.inv (h : a.Holds x) (he : a.apart = true) : a.inv.Holds x⁻¹ := by
  have ht : a.r < a.c.natAbs := of_decide_eq_true he
  have hne : a.c ≠ 0 := by omega
  have h0 : 0 < a.c.natAbs-a.r := by omega
  let z := (scale:ℤ)^2/a.c
  let r := z.natAbs*a.r + a.c.natAbs
  have hmin : (↑(a.c.natAbs-a.r):ℝ) ≤ |x*scale| := by
    rw [Nat.cast_sub ht.le,Int.cast_natAbs,Int.cast_abs,sub_le_comm]
    exact (abs_sub_abs_le_abs_sub _ _).trans (by rw [abs_sub_comm]; exact h)
  have hp : 0 < |x*scale| := lt_of_lt_of_le (by positivity) hmin
  have hx := left_ne_zero_of_mul (abs_pos.mp hp)
  have hr : |(scale:ℝ)^2 - (z:ℝ)*a.c| ≤ a.c.natAbs := by
    have hh := round ((scale:ℤ)^2) a.c hne
    rw [Int.cast_pow,Int.cast_natCast] at hh
    exact hh
  change |x⁻¹*scale-z| ≤ (↑(r/(a.c.natAbs-a.r)+1):ℝ)
  apply le_of_mul_le_mul_right _ hp
  apply le_trans _ (mul_le_mul_of_nonneg_left hmin (by positivity))
  simp only [Nat.cast_add,Nat.cast_one]
  apply le_trans _ (floor_bounds r h0).2
  rw [← abs_mul,show (x⁻¹*scale-z)*(x*scale) =
    -((z:ℝ)*(x*scale-a.c)) + ((scale:ℝ)^2-z*a.c) by field_simp; ring]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul]
  unfold r
  rw [Nat.cast_add,Nat.cast_mul,Int.cast_natAbs,Int.cast_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left h (abs_nonneg _)) hr

theorem Holds.div (h : a.Holds x) (k : b.Holds y) (he : b.apart = true) :
    (a.div b).Holds (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul (k.inv he)

end BallR

end Interpolation

end PlanarLJ.Spectral
