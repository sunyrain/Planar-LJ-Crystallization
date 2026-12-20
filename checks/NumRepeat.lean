import NumCeil
import InterpPeriod
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

def gapRate : ℝ := Real.pi*(0.54-0.34)
def gapCost (a b : ℤ) := if b = a then 1+gapRate else 0

theorem gap_pos : 0 < gapRate := by unfold gapRate; exact mul_pos Real.pi_pos (by norm_num)

theorem exp_index (n : ℤ) (hn : 0 ≤ n) (u : ℝ) :
    Real.exp (u*n) = Real.exp u ^ n.toNat := by
  rw [← Real.exp_nat_mul,← Int.cast_natCast,Int.toNat_of_nonneg hn,mul_comm]

theorem repeat_pair (a : ℤ) (e : Bool) (n : ℤ) (hn : 0 ≤ n) :
    ‖repeatCol n false a e‖ + ‖repeatCol n true a e‖ ≤
      gapCost a (n%36) * Real.exp (-gapRate)^n.toNat := by
  have hp := gap_pos
  have he := Real.exp_pos (-(gapRate*n))
  have hid : Real.pi*((0.34:ℝ)-0.54) = -gapRate := by unfold gapRate; ring
  rw [← exp_index n hn]
  by_cases ha : n%36 = a
  · cases e <;> simp [repeatCol,spike,transport,ha,hid,gapCost,abs_of_pos hp] <;> nlinarith [mul_pos hp he]
  simp [repeatCol,spike,transport,ha,gapCost]

theorem repeat_amount :
    (1+gapRate)*Real.exp (-gapRate)^36/(1-Real.exp (-gapRate)^36) ≤ repCap := by
  have hg : (πB.mul (τB.sub σB)).Holds gapRate := pi_ok.mul (tau_ok.sub sigma_ok)
  have hv := (hg.neg.checked (by decide +kernel)).power 36
  have hh : (BallR.frac 245 (10^12)).Holds repCap := by
    norm_num [repCap,BallR.Holds,BallR.scale,BallR.frac]
  exact (((BallR.one.add hg).mul hv).div (BallR.one.sub hv) (by decide +kernel)).le
    hh (by decide +kernel)

theorem repeat_budget {a : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 21) (e : Bool) :
    Budget (fun i => restrictRow i fun n d => repeatCol n d a e) repCap := by
  let r := Real.exp (-gapRate)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr gap_pos)
  have ht := tail_column (f := fun n d => repeatCol n d a e) (c := gapCost a)
    hr.le hr' (fun n _ hn => repeat_pair a e n (by omega))
  apply ht.real.mono
  apply le_trans _ repeat_amount
  unfold tailCost
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (pow_le_one₀ hr.le hr'.le))
  let m : Fin 36 := ⟨a.toNat+11,by omega⟩
  have hm : m.val = a.toNat+11 := rfl
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · have hp := gap_pos
    have hl : r^(m.val+25) ≤ r^36 := pow_le_pow_of_le_one hr.le hr'.le (by omega)
    unfold window gapCost
    split_ifs <;> first | exact mul_le_mul_of_nonneg_left hl (by positivity)
                        | rw [zero_mul]; positivity
                        | positivity
  intro j _ hj
  have hn : ((j.val:ℤ)+25)%36 ≠ a := by omega
  simp [window,gapCost,hn]

theorem repeats_bound (B : Bulk ℝ) : ColBound (matrix B).A repCap := by
  intro j
  have h := early_data j.1
  exact repeat_budget (a := early j.1) (by omega) h.2.1 j.2

end Interpolation

end PlanarLJ.Spectral
