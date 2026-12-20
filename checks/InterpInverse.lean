import InterpSpace
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {ι : Type} [Fintype ι]

def mv (M : Matrix ι ι ℝ) (x : Seq₁ ι) : Seq₁ ι := entries (M.mulVec x)

theorem mv_apply (M : Matrix ι ι ℝ) (x : Seq₁ ι) (i : ι) :
    mv M x i = ∑ j, M i j * x j := rfl

theorem mv_add (M : Matrix ι ι ℝ) (x y : Seq₁ ι) : mv M (x+y) = mv M x + mv M y := by
  apply lp.ext
  exact M.mulVec_add _ _

theorem mv_sub (M : Matrix ι ι ℝ) (x y : Seq₁ ι) : mv M (x-y) = mv M x - mv M y := by
  apply lp.ext
  exact M.mulVec_sub _ _

theorem mv_smul (M : Matrix ι ι ℝ) (a : ℝ) (x : Seq₁ ι) :
    mv M (a • x) = a • mv M x := by
  apply lp.ext
  exact M.mulVec_smul _ _

theorem mv_mul (M N : Matrix ι ι ℝ) (x : Seq₁ ι) :
    mv (M*N) x = mv M (mv N x) := by
  apply lp.ext
  exact (Matrix.mulVec_mulVec _ _ _).symm

theorem add_mv (M N : Matrix ι ι ℝ) (x : Seq₁ ι) :
    mv (M+N) x = mv M x + mv N x := by
  apply lp.ext
  exact Matrix.add_mulVec _ _ _

theorem sub_mv (M N : Matrix ι ι ℝ) (x : Seq₁ ι) :
    mv (M-N) x = mv M x - mv N x := by
  apply lp.ext
  exact Matrix.sub_mulVec _ _ _

theorem mv_bound {M : Matrix ι ι ℝ} {C : ℝ} (h : ColBound M C) (x : Seq₁ ι) :
    ‖mv M x‖ ≤ C*‖x‖ := by
  have e : mv M x = h.run x := by
    apply lp.ext
    funext i
    rw [h.at_row,mv_apply,act,tsum_fintype]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [e]
  exact h.norm_run x

variable [DecidableEq ι]

theorem one_mv (x : Seq₁ ι) : mv 1 x = x := by
  apply lp.ext
  exact Matrix.one_mulVec _

/-- A left approximate inverse. Only column sums of P and I - P M
need numerical enclosures. No determinant or exact inverse is an input. -/
structure Approx (M : Matrix ι ι ℝ) (L : ℝ) where
  P : Matrix ι ι ℝ
  ε : ℝ
  small : ε < 1
  size : ColBound P (L*(1-ε))
  residual : ColBound (1 - P*M) ε

namespace Approx
variable {M : Matrix ι ι ℝ} {L : ℝ} (h : Approx M L)
include h

theorem stable (x : Seq₁ ι) : ‖x‖ ≤ L*‖mv M x‖ := by
  have hr := mv_bound h.residual x
  rw [sub_mv,one_mv,mv_mul] at hr
  have hs := mv_bound h.size (mv M x)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h.small)
  linarith only [hr,hs,norm_le_norm_sub_add x (mv h.P (mv M x))]

theorem unit : IsUnit M := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  have hz : mv M (entries x) = mv M (entries y) := congrArg entries he
  have hs := h.stable (entries x - entries y)
  rw [mv_sub,hz,sub_self,norm_zero,mul_zero] at hs
  have heq := sub_eq_zero.mp (norm_le_zero_iff.mp hs)
  exact congrArg (fun v : Seq₁ ι => (v : ι → ℝ)) heq

theorem right (x : Seq₁ ι) : mv M (mv M⁻¹ x) = x := by
  rw [← mv_mul, Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp h.unit),one_mv]

theorem left (x : Seq₁ ι) : mv M⁻¹ (mv M x) = x := by
  rw [← mv_mul, Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp h.unit),one_mv]

theorem bound (y : Seq₁ ι) : ‖mv M⁻¹ y‖ ≤ L*‖y‖ := by
  simpa only [h.right] using h.stable (mv M⁻¹ y)

theorem defect (x y : Seq₁ ι) : ‖x - mv M⁻¹ y‖ ≤ L*‖mv M x - y‖ := by
  simpa only [mv_sub,h.right] using h.stable (x-mv M⁻¹ y)

end Approx

end Interpolation

end PlanarLJ.Spectral
