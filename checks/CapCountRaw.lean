import CapCountEdit
import CapGap
import CapStokesError
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count

open Classical

variable {B : Bulk ℝ} {F : ℕ → ℝ} {X : ℕ → Config ℝ} {h : ℕ → ℕ}
  {Y : ℕ → Layer} {e : ℝ} {Λ : Measure Pt} {f : Pt → ℝ}

/-- Each compactly supported test sees a discrepancy bounded by a
constant times the mesh size. The support need not contain the edits. -/
theorem raw_sub_count (hb : B.correct) (hm : ∀ n, minimum B n (F n))
    (hx : GroundSequence B F X) (hy : Confined B h Y e) (hp : Prepared B X h Y)
    (hf : Continuous f) (hk : HasCompactSupport f) :
    Tendsto (fun j => raw (h j) (Y j).p (X (h j)) f - count (Y j) f) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hf
  have hz := hy.mesh.mul_const (editsLimit B * 32 * C)
  rw [zero_mul] at hz
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall (fun _ => norm_nonneg _))
  filter_upwards [hp,hy.control] with j hj hyj
  obtain ⟨hs,n,he⟩ := hj
  have hw := ground_wide hb hm (hx (h j)).1 (hx (h j)).2
  have hu := editBudget realField hb hm (hx _).1 (hx _).2 (Y j).sep.1 he
  rw [natR_real] at hu
  rw [Real.norm_eq_abs]
  apply (raw_error hw (Stokes.loose_wide hyj.2.1) (hx _).1.1 he hs hC).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (by norm_num))
    ((norm_nonneg _).trans (hC origin))) (Y j).pos.le

theorem raw_iff (hb : B.correct) (hm : ∀ n, minimum B n (F n))
    (hx : GroundSequence B F X) (hy : Confined B h Y e) (hp : Prepared B X h Y) :
    RawLimit X h (fun j => (Y j).p) Λ ↔ Limit Y Λ := by
  constructor
  · intro H f hf hk
    have ht := (H f hf hk).sub (raw_sub_count hb hm hx hy hp hf hk)
    simpa only [sub_sub_cancel,sub_zero] using ht
  intro H f hf hk
  have ht := (raw_sub_count hb hm hx hy hp hf hk).add (H f hf hk)
  simpa only [sub_add_cancel,zero_add] using ht

end PlanarLJ.Cap.Count
