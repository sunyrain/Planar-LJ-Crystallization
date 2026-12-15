import GlueCounts
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck


def glueLoss (l m : ℝ) := 720000*(l^2/m^4) + 14904*m^2

theorem charge_sum {B : Bulk ℝ} {ν : Pt} {l : ℝ} {X : Config ℝ} {m : ℕ}
    (hu : unit ν) (hg : GlueSize l m) (hc : admissibleCell B Real.sqrt ν l X)
    (N k : ℕ) (i : CopyId) :
    vsum X (rowCharge B ν l X N m k i) ≤ cellPartial B ν l X k + glueLoss l m +
      144*l^2*fixedCut (¬central N i) := by
  unfold rowCharge
  rw [sum_add,sum_add,sum_add,sumConst,sumConst,natR_real]
  have ht := cell_count hu hg.large hc
  have h₁ := mul_le_mul_of_nonneg_right ht (fixedCut_pos (¬central N i))
  have h₂ := mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 5000/(m:ℝ)^4)
  have he : vsum X (cellRow B ν l X k) = cellPartial B ν l X k := rfl
  rw [he]
  unfold glueLoss
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₁,h₂,corner_total hu hg hc]

/-- An upper bound uniform in the exterior cutoff k. Four end cells
produce a single O(l²) term independent of the length of the array. -/
theorem glued_upper {B : Bulk ℝ} {ν a d : Pt} {l : ℝ} {X : Config ℝ} {m : ℕ}
    (hb : B.correct) (hu : unit ν) (hg : GlueSize l m) (hs : Stride B ν l a d)
    (hc : admissibleCell B Real.sqrt ν l X) (N k : ℕ) :
    energy B (copies a d X N).toList - (copies a d X N).toList.length * eStar B ≤
      2*(2*(N:ℝ)+1) * (cellPartial B ν l X k + glueLoss l m) + 13248*l^2 := by
  apply (charge_upper hb hu hg hs hc N k).trans
  apply (Finset.sum_le_sum (s:=stripIds N) (fun i _ => charge_sum hu hg hc N k i)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,stripIds_card,← Finset.mul_sum]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (ends_total N) (sq_nonneg l)]

end PlanarLJ.RealCheck
