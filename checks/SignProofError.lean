import SignModel
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

private theorem improved (j : ℕ) : 1.3*(4:ℝ)^j ≤ 2.14*6.7^j := by
  gcongr <;> norm_num

private theorem coeff_anti (j : ℕ) {s t : ℝ} (h : s ≤ t) :
    (if 0.7 ≤ t then 1.3*4^j else (2.14:ℝ)*6.7^j) ≤
    (if 0.7 ≤ s then 1.3*4^j else (2.14:ℝ)*6.7^j) := by
  split_ifs <;> first | exact le_rfl | exact improved j | linarith

theorem wave_anti (j : ℕ) {s t : ℝ} (h : s ≤ t) : waveError t j ≤ waveError s j := by
  have he : fastPrice true t j ≤ fastPrice true s j := by
    simp only [fastPrice,if_true]
    exact mul_le_mul (coeff_anti j h) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (by split <;> positivity)
  have hd : fastPrice false t j ≤ fastPrice false s j := by
    simp only [fastPrice,Bool.false_eq_true,if_false]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have ht : slowPrice true t j ≤ slowPrice true s j := by
    simp only [slowPrice,if_true]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hd he) (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) (by norm_num))

/-- Use the improved coefficient only if the whole input enclosure lies
on the improved side. The wider coefficient also covers intervals meeting
the transition point. -/
def waveErrB (a : BallR) (j : ℕ) : BallR :=
  let direct₀ := ((BallR.frac 27 10).power j).mul (((BallR.frac 628 1000).neg.mul a).exp)
  let c := if a.above (BallR.frac 7 10) then
      (BallR.frac 13 10).mul ((BallR.constant 4).power j)
    else (BallR.frac 214 100).mul ((BallR.frac 67 10).power j)
  let dual₀ := c.mul (((BallR.frac 122 100).neg.mul a).exp)
  let direct₁ := (BallR.frac 262 100).power j
  let dual₁ := (((BallR.constant 14).power j).smul 4).mul (((BallR.frac 6 10).neg.mul a).exp)
  ((BallR.frac 73 (10^6)).mul (direct₀.add dual₀)).add
    (((BallR.frac 5 (10^10)).smul 123).mul (direct₁.add dual₁))

theorem waveErr_ok {s : ℝ} {a : BallR} (hs : 0 ≤ s) (hu : s ≤ 30)
    (ha : a.Holds s) (j : ℕ) : waveError s j ≤ BallR.grid (waveErrB a j).mag := by
  let c : ℝ := if a.above (BallR.frac 7 10) then 1.3*4^j else 2.14*6.7^j
  have hc : (if 0.7 ≤ s then 1.3*4^j else (2.14:ℝ)*6.7^j) ≤ c := by
    unfold c
    by_cases ht : a.above (BallR.frac 7 10) = true
    · have hh : (BallR.frac 7 10).Holds 0.7 := by norm_num [BallR.Holds,BallR.frac,BallR.scale]
      rw [if_pos ht,if_pos (hh.le ha ht)]
    rw [if_neg ht]
    split
    · exact improved j
    exact le_rfl
  have he : waveError s j ≤
      73/10^6*(2.7^j*Real.exp (-0.628*s) + c*Real.exp (-1.22*s)) +
      123*(5/10^10)*(2.62^j + 4*14^j*Real.exp (-0.6*s)) := by
    simp only [waveError,fastPrice,slowPrice,Bool.false_eq_true,if_false,if_true,
      mul_comm (5/10^10:ℝ) 123]
    gcongr
  apply he.trans
  apply BallR.upper
  have hf : (BallR.frac 73 (10^6)).Holds (73/10^6) := by
    norm_num [BallR.Holds,BallR.frac,BallR.scale]
  have ht : (BallR.frac 5 (10^10)).Holds (5/10^10) := by
    norm_num [BallR.Holds,BallR.frac,BallR.scale]
  have h₁ : (BallR.frac 27 10).Holds 2.7 := by norm_num [BallR.Holds,BallR.frac,BallR.scale]
  have h₂ : (BallR.frac 628 1000).Holds 0.628 := by norm_num [BallR.Holds,BallR.frac,BallR.scale]
  have h₃ : (BallR.frac 122 100).Holds 1.22 := by norm_num [BallR.Holds,BallR.frac,BallR.scale]
  have h₄ : (BallR.frac 262 100).Holds 2.62 := by norm_num [BallR.Holds,BallR.frac,BallR.scale]
  have h₅ : (BallR.frac 6 10).Holds 0.6 := by norm_num [BallR.Holds,BallR.frac,BallR.scale]
  have hd : (if a.above (BallR.frac 7 10) then
      (BallR.frac 13 10).mul ((BallR.constant 4).power j)
    else (BallR.frac 214 100).mul ((BallR.frac 67 10).power j)).Holds c := by
    unfold c
    split
    · have hm : (BallR.frac 13 10).Holds 1.3 := by norm_num [BallR.Holds,BallR.frac,BallR.scale]
      simpa only [Nat.cast_ofNat] using hm.mul ((BallR.nat 4).power j)
    have hm : (BallR.frac 214 100).Holds 2.14 := by norm_num [BallR.Holds,BallR.frac,BallR.scale]
    have hn : (BallR.frac 67 10).Holds 6.7 := by norm_num [BallR.Holds,BallR.frac,BallR.scale]
    exact hm.mul (hn.power j)
  have h₆ := (h₂.neg.mul ha).exp (by rw [abs_le]; constructor <;> linarith)
  have h₇ := (h₃.neg.mul ha).exp (by rw [abs_le]; constructor <;> linarith)
  have h₈ := (h₅.neg.mul ha).exp (by rw [abs_le]; constructor <;> linarith)
  simpa only [Nat.cast_ofNat] using
    (hf.mul (((h₁.power j).mul h₆).add (hd.mul h₇))).add
      ((ht.smul 123).mul ((h₄.power j).add ((((BallR.nat 14).power j).smul 4).mul h₈)))

end Interpolation

end PlanarLJ.Spectral
