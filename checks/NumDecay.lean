import NumBand
import LapBound
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

def inRange (n : ℤ) :=
  ((qB n).smul 44).above ((BallR.frac 57 10).add (deltaB n).abs)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem ranges_checked : indices.all inRange = true := by decide +kernel

theorem node_bounds {n : ℤ} (hm : Mark n) : 5.7+|Δ n| ≤ 44*Q n := by
  have he := List.all_eq_true.mp ranges_checked (n%36) (by
    rw [← List.mem_toFinset,indices_set]; exact hm)
  have hh : (BallR.frac 57 10).Holds 5.7 := by
    norm_num [BallR.Holds,BallR.frac,BallR.scale]
  rw [(node_period n).1,(node_period n).2]
  have hq := (qB_ok (residue_mark hm)).smul 44
  rw [Nat.cast_ofNat] at hq
  exact (hh.add (residue_safe hm).2.abs).le hq he

namespace Laplace

variable {B : Bulk ℝ}

theorem step_bound (hb : B.correct) :
    Real.exp (Real.pi*0.34 - qScale B) ≤ 0.0774 := by
  have he := (pi_ok.mul sigma_ok).sub (qScale_ok hb)
  have ht : (BallR.frac 774 10000).Holds 0.0774 := by
    norm_num [BallR.Holds,BallR.frac,BallR.scale]
  exact (he.checked (by decide +kernel)).le ht (by decide +kernel)

theorem weighted_large (hb : B.correct) {n : ℕ} (hn : 25 ≤ n)
    (b : Bool) {j : ℕ} (hj : j ≤ 1) :
    |weighted B b 0.34 j n| ≤ (0.0774:ℝ)^n*(3.63^j*(1/84)) := by
  have hn' : (25:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 90 ≤ qScale B*n := by nlinarith [(scale_bounds hb).1]
  rw [weighted,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm _ (n:ℝ),Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le (step_bound hb) _)
    (amp_large hb b hj ht) (abs_nonneg _) (by positivity)

theorem raw_pair (hb : B.correct) (b : Bool) (i : ℕ) (hi : Active i) :
    |target B b (late i) 0.34 false| + |target B b (late i) 0.34 true| ≤
      (44/84)*(0.0774:ℝ)^(i+25) := by
  let n : ℤ := late i
  have he : (n:ℝ) = (↑(i+25:ℕ):ℝ) := by
    rw [show n = ↑(i+25:ℕ) by rw [Nat.cast_add,Nat.cast_ofNat]; exact if_pos hi,
      Int.cast_natCast]
  have hn : 0 < (n:ℝ) := he.symm ▸ (by positivity)
  have hj : jump B b n = 0 := by
    have := late_gap i hi
    simp [jump,show n ≠ 1 by unfold n; omega]
  have hq : 5.7+|Δ n| ≤ 44*Q n := node_bounds (late_mark i)
  have ha : |Real.pi*0.34-Δ n| ≤ 1.07+|Δ n| := by
    apply (abs_sub _ _).trans
    rw [abs_of_pos (show 0 < Real.pi*0.34 by positivity)]
    unfold n
    linarith [Real.pi_lt_d20]
  have h₀ := weighted_large hb (by omega : 25 ≤ i+25) b (by decide : 0 ≤ 1)
  have h₁ := weighted_large hb (by omega : 25 ≤ i+25) b (by decide : 1 ≤ 1)
  change |target B b n 0.34 false| + |target B b n 0.34 true| ≤ _
  simp only [target_eq hb b hn,hj,mul_zero,zero_add,Bool.false_eq_true,if_false,if_true,
    abs_div,abs_of_pos (q_pos n),← add_div,he]
  rw [div_le_iff₀ (q_pos n)]
  have hp := mul_le_mul ha h₀ (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hp
  apply (add_le_add h₀ ((abs_add_le _ _).trans (add_le_add h₁ hp))).trans
  norm_num only [pow_zero,pow_one]
  linarith only [mul_le_mul_of_nonneg_right hq (show 0 ≤ (0.0774:ℝ)^(i+25) by positivity)]

theorem raw_budget (hb : B.correct) (b : Bool) :
    Budget (fun i => restrictRow i fun n d => target B b n 0.34 d) (1.1/10^28) := by
  let r : ℝ := 0.0774
  let c := (44/84)*r^25
  have hr : 0 ≤ r := by norm_num [r]
  have hc : 0 ≤ c := by unfold c; positivity
  have hs := (hasSum_geometric_of_lt_one hr (by norm_num [r])).mul_left c
  apply Column.real
  apply Column.pair
  intro u
  apply le_trans _ ((hs.summable.sum_le_tsum u (fun _ _ => mul_nonneg hc
    (pow_nonneg hr _))).trans (hs.tsum_eq.trans_le (by norm_num [c,r])))
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : Active i
  · simp only [restrictRow,if_pos hi,Real.norm_eq_abs]
    rw [show c*r^i = 44/84*(0.0774:ℝ)^(i+25) by
      unfold c r; rw [pow_add]; ring]
    exact raw_pair hb b i hi
  simpa only [restrictRow,if_neg hi,norm_zero,zero_add] using
    (mul_nonneg hc (pow_nonneg hr i))

end Laplace

end Interpolation

end PlanarLJ.Spectral
