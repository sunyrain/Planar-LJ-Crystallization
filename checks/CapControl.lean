import CapLedger
import CapGap
import CapPrepare
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open Classical

variable {B : Bulk ℝ} {F : ℕ → ℝ} {X Z : Config ℝ} {n : ℕ}

private theorem fin_sum (hn : Z.Nodup) (f : Pt → ℝ) :
    vsum Z f = ∑ x ∈ Z.toFinset, f x := by
  rw [List.sum_toFinset _ hn]
  clear hn
  induction Z with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons,List.sum_cons,← ih]; rfl

theorem intact_total (hw : Wide X) (hn : Z.Nodup) :
    (∑ t ∈ triples X, faceReserve Z t) ≤ 2 * total2 Z (reserve Real.sqrt Z) := by
  unfold faceReserve total2
  rw [Finset.sum_comm,fin_sum hn,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.sum_comm,fin_sum hn,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  unfold intact
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  by_cases he : x = y
  · subst y
    rw [reserve,if_neg (show ¬ Gabriel Z x x from fun h => h.1 rfl),mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast triple_edge hw he) (reservePos _ _ _ _)

theorem missed_total (hw : Wide X) (he : Edits B X Z n) :
    (∑ t ∈ triples X, missed X Z t) ≤ 6*(n:ℝ) := by
  unfold missed
  rw [Finset.sum_comm]
  apply le_trans (b := ∑ _x ∈ X.toFinset \ Z.toFinset, (6:ℝ))
  · apply Finset.sum_le_sum
    intro x _
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast triple_degree hw x
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast edits_lost he) (by norm_num)

/-- Total squared strain on all original good faces. The first term is
paid by the residual energy after the edits. Each missing position
can spoil at most six faces of the original configuration. -/
theorem strain_bound (K : Comparison B Real.sqrt) (hw : Wide X)
    (hn : Z.Nodup) (hs : Loose Z) (he : Edits B X Z n) :
    (∑ t ∈ triples X, strain t) ≤ 3/8 * delta B Z + 18 * (n:ℝ) := by
  have h := Finset.sum_le_sum (s := triples X) (fun t ht => charge_strain hs ht)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  linarith only [h,intact_total hw hn,missed_total hw he,reserve_total K hn hs]

theorem ground_strain (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ k, minimum B k (F k)) (hx : admissible n X) (he : energy B X = F n) :
    (∑ t ∈ triples X, strain t) ≤
      3/8 * upperC B * √(n:ℝ) + 18 * editsLimit B := by
  obtain ⟨Z,k,hed,hn,hs,hk⟩ := groundEdits realField hb packing_b hm hx he
  have hi := (editsBound hed).2.2
  have hu := surfaceUpper realField hb hm n
  rw [natR_real] at hk hu
  rw [natR_real,show delta B X = F n - natR n*eStar B by rw [delta,he,hx.2],natR_real] at hi
  unfold editsLimit
  linarith only [strain_bound K (ground_wide hb hm hx he) hn hs hed,hu,hi,hk,
    Nat.cast_nonneg (α := ℝ) k]

end PlanarLJ.Cap
