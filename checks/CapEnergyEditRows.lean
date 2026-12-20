import CapRimPair
import CapLedger
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count

open Classical

variable {B : Bulk ℝ} {X Z : Config ℝ} {w : Pt → ℝ} {U : Finset Pt}
  {C : ℝ} {n : ℕ} {x : Pt}

/-- An absolute bound on a complete row. The signed row and the sum
of the attractive coefficients already control both signs. -/
theorem absolute_row (hb : B.correct) (hs : PlanarLJ.Analysis.Sep (1/2) X)
    (hx : x ∈ X) : (∑ y ∈ X.toFinset, |pair B x y|) ≤ 820000 := by
  have ha := sumCompare X (fun y => |pair B x y|)
    (fun y => pair B x y + 4 * coeff B x y) (by
      intro y _
      dsimp only
      rw [pairCoeff,abs_le]
      constructor <;> linarith only [sq_nonneg (coeff B x y),coeffPos hb x y])
  rw [sum_add,sum_mul,vsum_finset hs.1] at ha
  have hu := (Rim.crude hb hs hx).2
  unfold rowDelta at hu
  linarith only [ha,hu,negativeBulk hb,Rim.coeff_total hb (by norm_num) hs hx,alphaTwo hb]

private def onSites (B : Bulk ℝ) (U : Finset Pt) (w : Pt → ℝ) :=
  ∑ x ∈ U, w x * ((∑ y ∈ U, pair B x y) / 2 - eStar B)

/-- The deleted rows and the other ends of all broken interactions.
No smoothness of the weights is used. -/
private theorem drop_sites (B : Bulk ℝ) (hn : X.Nodup) (hu : U ⊆ X.toFinset) (w : Pt → ℝ) :
    (vsum X fun x => w x * rowDelta B X x) - onSites B U w =
      ∑ y ∈ X.toFinset \ U, (w y * rowDelta B X y + ∑ x ∈ U, w x * (pair B y x / 2)) := by
  rw [vsum_finset hn,← Finset.sum_sdiff hu,add_sub_assoc,Finset.sum_add_distrib]
  apply congrArg (_ + ·)
  rw [onSites,← Finset.sum_sub_distrib,Finset.sum_comm (s := X.toFinset \ U)]
  apply Finset.sum_congr rfl
  intro x _
  rw [rowDelta,vsum_finset hn,← Finset.mul_sum,← Finset.sum_div]
  have hh : (∑ y ∈ X.toFinset \ U, pair B y x) =
      (∑ y ∈ X.toFinset, pair B x y) - ∑ y ∈ U, pair B x y := by
    rw [← Finset.sum_sdiff_eq_sub hu]
    exact Finset.sum_congr rfl fun y _ => pairSymm B y x
  rw [hh]
  ring

private theorem drop_bound (hb : B.correct) (hs : PlanarLJ.Analysis.Sep (1/2) X)
    (hu : U ⊆ X.toFinset) (hw : ∀ x ∈ X, |w x| ≤ C) :
    |(vsum X fun x => w x * rowDelta B X x) - onSites B U w| ≤
      (X.toFinset \ U).card * (810000*C) := by
  rw [drop_sites B hs.1 hu,← nsmul_eq_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_card_nsmul
  intro y hy
  have hh := List.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1
  have hc : 0 ≤ C := (abs_nonneg _).trans (hw y hh)
  have h₁ : |w y * rowDelta B X y| ≤ C*400000 := by
    rw [abs_mul]
    exact mul_le_mul (hw y hh) (abs_le.mpr (by
      constructor <;> linarith only [(Rim.crude hb hs hh).1,(Rim.crude hb hs hh).2]))
      (abs_nonneg _) hc
  have h₂ : |∑ x ∈ U, w x * (pair B y x / 2)| ≤ C*(820000/2) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h : (∑ x ∈ U, |pair B y x|) ≤ 820000 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => abs_nonneg _)).trans
        (absolute_row hb hs hh)
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)) hc)
    rw [Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right (hw x (List.mem_toFinset.mp (hu hx))) (by positivity)
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- The same bound applies to a sequence of deletions and short moves,
with separation assumed only at its two endpoints. -/
theorem energy_edits (hb : B.correct) (hs : PlanarLJ.Analysis.Sep (1/2) X)
    (hz : PlanarLJ.Analysis.Sep (1/2) Z) (he : Edits B X Z n)
    (hc : 0 ≤ C) (hw : ∀ x, x ∈ X ∨ x ∈ Z → |w x| ≤ C) :
    |(vsum X fun x => w x * rowDelta B X x) - (vsum Z fun x => w x * rowDelta B Z x)| ≤
      (n:ℝ) * (1620000*C) := by
  have h₀ := edits_lost he
  have h₁ : (Z.toFinset \ X.toFinset).card ≤ n := by
    apply le_trans _ h₀
    rw [Finset.card_sdiff_le_card_sdiff_iff,List.toFinset_card_of_nodup hs.1,
      List.toFinset_card_of_nodup hz.1]
    exact (editsBound he).1
  have a := drop_bound (w := w) hb hs (Finset.inter_subset_left (s₂ := Z.toFinset))
    (fun x hx => hw x (Or.inl hx))
  have b := drop_bound (w := w) hb hz (Finset.inter_subset_right (s₁ := X.toFinset))
    (fun x hx => hw x (Or.inr hx))
  rw [Finset.sdiff_inter_self_left] at a
  rw [Finset.sdiff_inter_self_right,abs_sub_comm] at b
  apply (abs_sub_le _ (onSites B (X.toFinset ∩ Z.toFinset) w) _).trans
  apply (add_le_add a b).trans
  rw [← add_mul]
  have hu : ((X.toFinset \ Z.toFinset).card : ℝ) +
      ((Z.toFinset \ X.toFinset).card : ℝ) ≤ (n:ℝ) + n := by
    exact_mod_cast Nat.add_le_add h₀ h₁
  exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 810000*C)).trans_eq (by ring)

end PlanarLJ.Cap.Count
