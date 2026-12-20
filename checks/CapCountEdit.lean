import CapCountChange
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count

open Classical

variable {B : Bulk ℝ} {X Z : Config ℝ} {n : ℕ} {f : Pt → ℝ} {C : ℝ}

private theorem sum_bound (hf : ∀ x, ‖f x‖ ≤ C) (S : Finset Pt) :
    |∑ x ∈ S, f x| ≤ S.card * C := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [nsmul_eq_mul,Real.norm_eq_abs] using Finset.sum_le_card_nsmul S _ C
    (fun x _ => hf x)

theorem edits_sum (hw : Wide X) (hz : Wide Z) (hx : X.Nodup) (ht : Z.Nodup)
    (he : Edits B X Z n) (hf : ∀ x, ‖f x‖ ≤ C) :
    |(∑ x ∈ bad X, f x) - ∑ x ∈ bad Z, f x| ≤ (n:ℝ) * 32 * C := by
  rw [← Finset.sum_sdiff_sub_sum_sdiff]
  apply (abs_sub _ _).trans
  apply (add_le_add (sum_bound hf _) (sum_bound hf _)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast changed_card hw hz hx ht he)
    ((norm_nonneg _).trans (hf origin))

/-- These are the positions before the bounded edits, tested at the
original scale and at the center selected by the prepared sequence. -/
def raw (N : ℕ) (p : Pt) (X : Config ℝ) (f : Pt → ℝ) :=
  (1/√(N:ℝ)) * ∑ x ∈ bad X, f (relocate Real.sqrt N p x)

def RawLimit (X : ℕ → Config ℝ) (h : ℕ → ℕ) (p : ℕ → Pt) (Λ : Measure Pt) : Prop :=
  ∀ f : Pt → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun j => raw (h j) (p j) (X (h j)) f) atTop (𝓝 (∫ x, f x ∂Λ))

theorem raw_error {Y : Layer} {N : ℕ} (hw : Wide X) (hz : Wide Y.X) (hx : X.Nodup)
    (he : Edits B X Y.X n) (hs : Y.ε = 1/√(N:ℝ)) (hf : ∀ x, ‖f x‖ ≤ C) :
    |raw N Y.p X f - count Y f| ≤ Y.ε * ((n:ℝ) * 32 * C) := by
  have hp : ∀ x, relocate Real.sqrt N Y.p x = Y.point x := by
    intro x
    rw [relocate,natR_real,Layer.point,hs]
  unfold raw count
  simp_rw [hp,← hs]
  rw [← mul_sub,abs_mul,abs_of_pos Y.pos]
  exact mul_le_mul_of_nonneg_left (edits_sum hw hz hx Y.sep.1 he
    (f := fun x => f (Y.point x)) (fun x => hf _)) Y.pos.le

end PlanarLJ.Cap.Count
