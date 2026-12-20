import SignWeights
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

open Hints

variable {B : Bulk ℝ}

/-- The same certified residual controls any additional output matrix.
Only the product with the approximate inverse needs a new enclosure. -/
theorem Approx.output {ι : Type} [Fintype ι] [DecidableEq ι]
    {M D : Matrix ι ι ℝ} {L A C : ℝ} (h : Approx M L)
    (hd : ColBound D A) (ha : 0 ≤ A) (he : 0 ≤ h.ε) (hp : ColBound (D*h.P) C)
    (x : Seq₁ ι) : ‖mv D x‖ ≤ (C + A*h.ε*L)*‖mv M x‖ := by
  have hr := mv_bound h.residual x
  rw [sub_mv,one_mv,mv_mul] at hr
  have hx := hr.trans (mul_le_mul_of_nonneg_left (h.stable x) he)
  apply (norm_le_norm_sub_add (mv D x) (mv (D*h.P) (mv M x))).trans
  rw [add_mul,add_comm (C * _),mul_assoc (A*_ : ℝ),mul_assoc A,mv_mul]
  apply add_le_add
  · rw [← mv_sub]
    exact (mv_bound hd _).trans (mul_le_mul_of_nonneg_left hx ha)
  rw [← mv_mul]
  exact mv_bound hp _

theorem weighted_gain (hb : B.correct) (b : Bool) (x : Seq₁ Slot) :
    ‖mv wDiag x‖ ≤ (↑(wLimit b)+1)*‖mv (system (matrix B).T b) x‖ := by
  let h := approx (finite_enclosed hb) b (by cases b; exact minus_ok; exact plus_ok)
  apply (h.output wdiag_bound (by norm_num)
    (by change (0:ℝ) ≤ 1/100000; norm_num) (wprod_bound b) x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change (wLimit b:ℝ)+47*(1/100000)*normCap b ≤ _
  cases b <;> norm_num [normCap]

theorem coupled_gain (hb : B.correct) (x : Twin Slot) (b : Bool) :
    ‖mv wDiag (side b x)‖ ≤ 349*‖couple (matrix B).T x‖ := by
  let y := couple (matrix B).T x
  have hp : mv (system (matrix B).T true) (x.1+x.2) = y.1+y.2 := by
    simp only [y,couple,system,if_true,add_mv,one_mv,mv_add]
    abel
  have hq : mv (system (matrix B).T false) (x.1-x.2) = y.1-y.2 := by
    simp only [y,couple,system,Bool.false_eq_true,if_false,sub_mv,one_mv,mv_sub]
    abel
  have h₁ := weighted_gain hb true (x.1+x.2)
  have h₂ := weighted_gain hb false (x.1-x.2)
  rw [hp,mv_add] at h₁
  rw [hq,mv_sub] at h₂
  norm_num only [wLimit,Bool.false_eq_true,if_true,if_false,Nat.cast_ofNat] at h₁ h₂
  have hh : ‖mv wDiag x.1 + mv wDiag x.2‖ + ‖mv wDiag x.1 - mv wDiag x.2‖ ≤
      2*(349*‖y‖) := by
    linarith only [h₁,h₂,norm_add_le y.1 y.2,norm_sub_le y.1 y.2,norm_fst_le y,norm_snd_le y]
  let p := mv wDiag x.1
  let q := mv wDiag x.2
  change ‖p+q‖ + ‖p-q‖ ≤ _ at hh
  cases b
  · have h := norm_add_le (p+q) (p-q)
    rw [show p+q+(p-q) = (2:ℝ) • p by module,norm_smul,Real.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 2)] at h
    exact (show ‖p‖ ≤ 349*‖y‖ by linarith only [h,hh])
  have h := norm_sub_le (p+q) (p-q)
  rw [show p+q-(p-q) = (2:ℝ) • q by module,norm_smul,Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)] at h
  exact (show ‖q‖ ≤ 349*‖y‖ by linarith only [h,hh])

theorem input_defect (hb : B.correct) :
    ‖couple (matrix B).T (fastSolution hb - trialVector)‖ ≤ 208/10^9 := by
  have he : couple (matrix B).T (fastSolution hb) =
      (certified hb).adjusted (tailSolution hb) := by
    have hh := (((certified hb).equations _ _).mp (exact_system hb)).1
    rw [hh,System.Bounds.fast,(certified hb).inverse.solve]
  have hd : ‖(certified hb).adjusted (tailSolution hb) - (matrix B).rhs‖ ≤ 376*(5/10^10) := by
    apply twin_le
    intro b
    rw [side_sub,System.Bounds.adjusted,System.rhs,side_both,side_both,sub_right_comm,
      sub_self,zero_sub,norm_neg]
    exact ((certified hb).finite.norm_run _).trans
      (mul_le_mul_of_nonneg_left (side_errors hb _).2 (by norm_num))
  rw [couple_sub,he]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (matrix B).rhs _).trans
  rw [norm_sub_rev (matrix B).rhs]
  linarith only [hd,trial_error hb]

theorem spectrum_error (hb : B.correct) (b : Bool) :
    (∑ j : Mode, ‖modeMix (side b (fastSolution hb)) j - modeMix (side b trialVector) j‖)
    ≤ 73/10^6 := by
  apply (mode_change _ _).trans
  rw [← side_sub]
  apply (coupled_gain hb _ b).trans
  linarith only [input_defect hb]

end Interpolation

end PlanarLJ.Spectral
