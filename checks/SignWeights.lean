import InterpExact
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

open Hints

/-- Rounded-up Fourier ℓ¹ norms of the adjustable trigonometric
columns, in hundredths. Taking the weight before the inverse avoids
multiplying two unrelated worst-column estimates. -/
def hundredths (i : Slot) : ℕ :=
  [745,2535,328,1572,251,1293,188,781,258,614,231,635,374,794,1776,1805,
    2191,2452,3888,4608].getD (place i) 0

def wCost (i : Slot) : ℝ := hundredths i / 100
def wDiag := Matrix.diagonal wCost
def wB (i : Slot) := BallR.frac (hundredths i) 100
def wTotalB (i : Slot) := foldR freqs fun j => BallR.exactGrid (waveNorm (idx i) j)
def wProduct (b : Bool) (i j : Slot) := (wB i).mul (pB b i j)
def wLimit (b : Bool) : ℕ := if b then 296 else 51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
theorem weights_checked : slots.all (fun i => (wB i).above (wTotalB i)) = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
theorem wprod_checked (b : Bool) : normCheck (wProduct b) (BallR.constant (wLimit b)) = true :=
  by cases b <;> decide +kernel

theorem wB_ok (i : Slot) : (wB i).Holds (wCost i) := by
  simpa only [Nat.cast_ofNat] using BallR.ratio (hundredths i) (by decide : 0 < 100)

theorem wCost_nonneg (i : Slot) : 0 ≤ wCost i := by unfold wCost; positivity

theorem wCost_bound (i : Slot) :
    (∑ j : Mode, ‖fourier (early i.1) i.2 j‖) ≤ wCost i := by
  have h := sum_modes_real (fun j => BallR.exactGrid (waveNorm (idx i) j))
    (fun j => BallR.grid (waveNorm (idx i) j)) (fun _ _ => BallR.grid_ok _)
  exact (Finset.sum_le_sum (fun j _ => BallR.norm_upper (wave_slot i j.2))).trans
    (h.le (wB_ok i) (List.all_eq_true.mp weights_checked i (slots_mem i)))

theorem wdiag_bound : ColBound wDiag 47 := by
  intro j
  rw [budget_finite]
  simp only [wDiag,Matrix.diagonal_apply,apply_ite abs,abs_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,abs_of_nonneg (wCost_nonneg _)]
  have h : ∀ i : Slot, hundredths i ≤ 4700 := by simp only [Prod.forall]; decide +kernel
  unfold wCost
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 100)]
  exact_mod_cast h j

theorem wprod_bound (b : Bool) : ColBound (wDiag * P b) ↑(wLimit b) :=
  normCheck_ok _ _ (fun i j => by
    rw [wDiag,Matrix.diagonal_mul]
    exact (wB_ok i).mul (exact_hint _)) (BallR.nat _) (wprod_checked b)

theorem mode_change (x y : Seq₁ Slot) :
    (∑ j : Mode, ‖modeMix x j - modeMix y j‖) ≤ ‖mv wDiag (x-y)‖ := by
  have he (j : Mode) : modeMix x j - modeMix y j =
      ∑ i : Slot, ↑(x i - y i) * fourier (early i.1) i.2 j := by
    simp only [modeMix,add_sub_add_left_eq_sub,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib]
  simp_rw [he]
  apply (Finset.sum_le_sum fun j _ => norm_sum_le _ _).trans
  rw [Finset.sum_comm,finite_norm]
  apply Finset.sum_le_sum
  intro i _
  change _ ≤ |(Matrix.diagonal wCost).mulVec (x-y : Seq₁ Slot) i|
  rw [Matrix.mulVec_diagonal,abs_mul,abs_of_nonneg (wCost_nonneg _),mul_comm (wCost _)]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (wCost_bound i) (abs_nonneg _)

end Interpolation

end PlanarLJ.Spectral
