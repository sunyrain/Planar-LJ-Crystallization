import LapSplit
import InterpContacts
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Laplace

def pA (b : Bool) : ℤ := if b then 4 else -7
def pC (b : Bool) : ℤ := if b then 1 else -4
def jump (B : Bulk ℝ) (b : Bool) (n : ℤ) :=
  if b then 0 else if n = 1 then Dcost / unitCost B else 0

def amp (B : Bulk ℝ) (b : Bool) (j : ℕ) (t : ℝ) :=
  (-qScale B)^j * sign b *
    (a₀ B * M (pA b-j) t - c₀ B * M (pC b-j) t)

def ljPart (B : Bulk ℝ) (b : Bool) (j : ℕ) (s : ℝ) :=
  (-qScale B)^j * sign b *
    (a₀ B * J (pA b-j) (qScale B*s) - c₀ B * J (pC b-j) (qScale B*s))

variable {B : Bulk ℝ} {s : ℝ}

theorem part_exp (B : Bulk ℝ) (b : Bool) (j : ℕ) (s : ℝ) :
    ljPart B b j s = Real.exp (-(qScale B*s)) * amp B b j (qScale B*s) := by
  unfold ljPart amp M
  rw [mul_left_comm (a₀ B),mul_left_comm (c₀ B),← mul_sub,
    mul_left_comm ((-qScale B)^j * sign b),← mul_assoc,← Real.exp_add,neg_add_cancel,
    Real.exp_zero,one_mul]

theorem composed_diff (hb : B.correct) (hs : 0 < s) (p : ℤ) :
    HasDerivAt (fun y => J p (qScale B*y)) (-qScale B*J (p-1) (qScale B*s)) s := by
  have hd := (J_diff p (mul_pos (qScale_pos hb) hs)).comp s
    ((hasDerivAt_id' s).const_mul (qScale B))
  apply hd.congr_deriv
  ring

theorem part_diff (hb : B.correct) (hs : 0 < s) (b : Bool) (j : ℕ) :
    HasDerivAt (ljPart B b j) (ljPart B b (j+1) s) s := by
  have ha := (composed_diff hb hs (pA b-j)).const_mul (a₀ B)
  have hc := (composed_diff hb hs (pC b-j)).const_mul (c₀ B)
  apply ((ha.sub hc).const_mul ((-qScale B)^j * sign b)).congr_deriv
  rw [ljPart,pow_succ,Nat.cast_succ,← sub_sub,← sub_sub]
  ring

theorem raw_eq (hb : B.correct) (hs : 0 < s) (b : Bool) (n : ℤ) :
    raw B b n s = unitCost B * (jump B b n + ljPart B b 0 s) := by
  cases b
  · simp only [raw,jump,ljPart,pA,pC,sign,Bool.false_eq_true,if_false,
      pow_zero,Nat.cast_zero,sub_zero,one_mul,add_sub_assoc,U_split hb hs]
    split
    · rw [mul_add,mul_div_cancel₀ _ (unit_pos hb).ne']
    simp
  simp only [raw,jump,ljPart,pA,pC,sign,if_true,pow_zero,Nat.cast_zero,sub_zero,
    one_mul,zero_add,V_split hb hs]
  ring

theorem raw_diff (hb : B.correct) (hs : 0 < s) (b : Bool) (n : ℤ) :
    HasDerivAt (raw B b n) (unitCost B * ljPart B b 1 s) s := by
  apply (((part_diff hb hs b 0).const_add (jump B b n)).const_mul (unitCost B)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with y hy
  exact raw_eq hb hy b n

def weighted (B : Bulk ℝ) (b : Bool) (v : ℝ) (j : ℕ) (s : ℝ) :=
  Real.exp ((Real.pi*v-qScale B)*s) * amp B b j (qScale B*s)

theorem weighted_eq (B : Bulk ℝ) (b : Bool) (v : ℝ) (j : ℕ) (s : ℝ) :
    weighted B b v j s = Real.exp (Real.pi*v*s) * ljPart B b j s := by
  rw [part_exp,← mul_assoc,← Real.exp_add,weighted,sub_mul,sub_eq_add_neg]

theorem target_eq (hb : B.correct) (b : Bool) {n : ℤ} (hn : 0 < (n:ℝ)) (v : ℝ) (d : Bool) :
    target B b n v d =
      let y := Real.exp (Real.pi*v*n)*jump B b n + weighted B b v 0 n
      (if d then weighted B b v 1 n + (Real.pi*v-Δ n)*y else y) / Q n := by
  have hu := (unit_pos hb).ne'
  have hq := (q_pos n).ne'
  dsimp only
  rw [target,sample,(raw_diff hb hn b n).deriv,raw_eq hb hn,weighted_eq,weighted_eq]
  cases d <;> simp only [Bool.false_eq_true,if_false,if_true] <;> field_simp

end Laplace

end Interpolation

end PlanarLJ.Spectral
