import LapTarget
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace BallR

def power (a : BallR) : ℕ → BallR
  | 0 => constant 1
  | n+1 => (power a n).mul a

theorem Holds.power {a : BallR} {x : ℝ} (h : a.Holds x) (n : ℕ) :
    (a.power n).Holds (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

def safe (a : BallR) := decide (a.mag ≤ 512*scale)

theorem Holds.checked {a : BallR} {x : ℝ} (h : a.Holds x) (he : a.safe = true) :
    a.exp.Holds (Real.exp x) := by
  apply h.exp
  apply le_of_mul_le_mul_right _ positive
  exact h.magnitude.trans (by exact_mod_cast (show a.mag ≤ 512*scale from of_decide_eq_true he))

end BallR

namespace Laplace

def positiveB (a : BallR) : ℕ → BallR
  | 0 => a.inv
  | m+1 => ((BallR.constant 1).add ((positiveB a m).smul (m+1))).div a

def momentB (p : ℤ) (a : BallR) (depth : ℕ) : Bool × BallR :=
  if p ≤ -2 then (a.apart,positiveB a (-p-2).toNat) else fraction p a depth

variable {a : BallR} {t : ℝ}

theorem positive_ok (ht : 0 < t) (ha : a.Holds t) (he : a.apart = true) (m : ℕ) :
    (positiveB a m).Holds (M (-(m:ℤ)-2) t) := by
  induction m with
  | zero =>
    have h := scaled_first (-2) ht
    norm_num at h
    have hv : M (-2) t = t⁻¹ := by
      rw [← one_div,eq_div_iff ht.ne',mul_comm,h]
    simpa only [Nat.cast_zero,neg_zero,zero_sub,hv,positiveB] using ha.inv he
  | succ m ih =>
    have h := scaled_first (-(m:ℤ)-3) ht
    rw [show -(m:ℤ)-3+1 = -(m:ℤ)-2 by ring] at h
    push_cast at h
    have hv : M (-(↑(m+1:ℕ):ℤ)-2) t = (1+↑(m+1:ℕ)*M (-(m:ℤ)-2) t)/t := by
      rw [Nat.cast_succ,show -((m:ℤ)+1)-2 = -(m:ℤ)-3 by ring,eq_div_iff ht.ne',Nat.cast_succ]
      linarith only [h]
    rw [hv]
    exact (BallR.one.add (ih.smul _)).div ha he

theorem moment_ok (p : ℤ) (ht : 0 < t) (ha : a.Holds t) {depth : ℕ}
    (he : (momentB p a depth).1 = true) : (momentB p a depth).2.Holds (M p t) := by
  by_cases hp : p ≤ -2
  · rw [momentB,if_pos hp] at he ⊢
    have h := positive_ok ht ha he (-p-2).toNat
    rw [show -(↑(-p-2).toNat:ℤ)-2 = p by omega] at h
    exact h
  rw [momentB,if_neg hp] at he ⊢
  exact fraction_ok (by omega) ht ha depth he

def combo (b : Bool) (j : ℕ) (a : BallR) (depth : ℕ) :=
  let u := momentB (pA b-j) a depth
  let v := momentB (pC b-j) a depth
  let c := qScaleB.neg.power j
  (u.1 && v.1,(if b then c.neg else c).mul ((coreA.mul u.2).sub (coreC.mul v.2)))

variable {B : Bulk ℝ}

theorem combo_ok (hb : B.correct) (ht : 0 < t) (ha : a.Holds t)
    (b : Bool) (j : ℕ) {k : ℕ} (he : (combo b j a k).1 = true) :
    (combo b j a k).2.Holds (amp B b j t) := by
  have hh : (if b then (qScaleB.neg.power j).neg else qScaleB.neg.power j).Holds
      ((-qScale B)^j*sign b) := by
    cases b <;> simp only [sign,Bool.false_eq_true,if_false,if_true,mul_neg_one,mul_one]
    · exact (qScale_ok hb).neg.power j
    exact ((qScale_ok hb).neg.power j).neg
  rw [combo] at he ⊢
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp he
  exact hh.mul (((coreA_ok hb).mul (moment_ok _ ht ha hu)).sub
    ((coreC_ok hb).mul (moment_ok _ ht ha hv)))

def weightB (b : Bool) (j : ℕ) (v s : BallR) (depth : ℕ) :=
  let u := combo b j (qScaleB.mul s) depth
  let f := ((πB.mul v).sub qScaleB).mul s
  (u.1 && f.safe,f.exp.mul u.2)

theorem weighted_ok (hb : B.correct) {s v : ℝ} {r w : BallR} (hs : 0 < s)
    (hr : r.Holds s) (hw : w.Holds v) (b : Bool) (j : ℕ) {k : ℕ}
    (he : (weightB b j w r k).1 = true) :
    (weightB b j w r k).2.Holds (weighted B b v j s) := by
  rw [weightB] at he ⊢
  obtain ⟨ha,hf⟩ := Bool.and_eq_true_iff.mp he
  exact ((((pi_ok.mul hw).sub (qScale_ok hb)).mul hr).checked hf).mul
    (combo_ok hb (mul_pos (qScale_pos hb) hs) ((qScale_ok hb).mul hr) b j ha)

end Laplace

end Interpolation

end PlanarLJ.Spectral
