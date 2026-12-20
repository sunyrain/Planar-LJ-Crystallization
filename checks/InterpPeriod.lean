import InterpColumn
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

theorem node_period (n : ℤ) : Q n = Q (n%36) ∧ Δ n = Δ (n%36) := by
  have ph (j : ℤ) : φ j n = φ j ((n%36 : ℤ):ℝ) + (↑(n/36:ℤ):ℝ)*Real.pi := by
    have he := phase_at n n
    unfold φ at he ⊢
    linarith only [he]
  have hu : |(-1:ℝ)^(n/36)| = 1 := by rw [← Real.norm_eq_abs,norm_zpow]; simp
  simp only [Q,fastC,cof,Δ,Int.emod_emod]
  constructor
  · congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    change (2*Real.sin (φ j n))^2 = (2*Real.sin (φ j ((n%36 : ℤ):ℝ)))^2
    rw [ph,Real.sin_add_int_mul_pi]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hu with hs|hs <;> rw [hs] <;> ring
  apply Finset.sum_congr rfl
  intro j _
  rw [logTerm,logTerm,ph,Real.cos_add_int_mul_pi,Real.sin_add_int_mul_pi]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hu with hs|hs <;> simp [hs]

def window (c : ℤ → ℝ) (r : ℝ) (i : Fin 36) :=
  if Active i then c (((i.val:ℤ)+25)%36)*r^(i.val+25) else 0

def tailCost (c : ℤ → ℝ) (r : ℝ) := (∑ i : Fin 36, window c r i)/(1-r^36)

def finiteCost (c : ℤ → ℝ) (r : ℝ) :=
  ∑ i : Fin 10, c (early i)*r^(early i).toNat

variable {E : Type} [SeminormedAddCommGroup E] {f : ℤ → Bool → E} {c : ℤ → ℝ} {r : ℝ}

theorem finite_column
    (h : ∀ n : ℤ, Mark n → 1 ≤ n →
      ‖f n false‖ + ‖f n true‖ ≤ c (n%36)*r^n.toNat) :
    Column (finiteRows.read f) (finiteCost c r) := by
  apply Column.pair
  intro u
  apply (Finset.sum_le_univ_sum_of_nonneg fun i => add_nonneg (norm_nonneg _) (norm_nonneg _)).trans
  apply Finset.sum_le_sum
  intro i _
  simpa only [early_mod] using h (early i) (early_mark i) (early_data i).1

theorem tail_column (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ n : ℤ, Mark n → 25 ≤ n →
      ‖f n false‖ + ‖f n true‖ ≤ c (n%36)*r^n.toNat) :
    Column (tailRows.read f) (tailCost c r) := by
  apply Column.pair
  apply period_sum (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
    (pow_nonneg hr 36) (pow_lt_one₀ hr hr' (by decide : 36 ≠ 0))
  intro k
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have he : ((↑(k*36+j.val:ℕ):ℤ)+25)%36 = ((j.val:ℤ)+25)%36 := by omega
  have ha : Active (k*36+j.val) ↔ Active j.val := by rw [Active,Active,he]
  simp only [Rows.read,tailRows,window]
  by_cases hj : Active j
  · have hk := ha.mpr hj
    have hb := h _ (late_mark _) (late_gap _ hk)
    rw [late,if_pos hk,he,show ((↑(k*36+j.val:ℕ):ℤ)+25).toNat = j.val+25+36*k by omega,
      pow_add,pow_mul,← mul_assoc] at hb
    simpa only [if_pos hk,if_pos hj,late] using hb
  simp [hj,ha]

end Interpolation

end PlanarLJ.Spectral
