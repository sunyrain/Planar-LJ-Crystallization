import SignDirect
import SignFourier
import SignBend
import SignActual
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {B : Bulk ℝ} {K : Kernel} {p : ProfileJet}

theorem compact_pair (h : SignLaw B K p) (hp : Tracks B p)
    (b : Bool) (s : ℝ) (hl : (if b then 1/50 else (131/100:ℝ)^2) ≤ s)
    (hr : s ≤ 29/2) : 0 ≤ p b false 0 s ∧ (¬ Node s → 0 < p b false 0 s) := by
  cases b
  · apply Span.direct h hp s
    norm_num [markAt,Set.mem_Icc] at hl hr ⊢
    exact ⟨hl,hr⟩
  apply Span.fourier h hp s
  norm_num [markAt,Set.mem_Icc] at hl hr ⊢
  exact ⟨hl,hr⟩

theorem compact_check (h : SignLaw B K p) (hp : Tracks B p)
    (b : Bool) (s : ℝ) (hl : (if b then 1/50 else (131/100:ℝ)^2) ≤ s)
    (hr : s ≤ 29/2) : 0 ≤ p b false 0 s :=
  (compact_pair h hp b s hl hr).1

theorem compact_strict (h : SignLaw B K p) (hp : Tracks B p)
    (b : Bool) (s : ℝ) (hl : (if b then 1/50 else (131/100:ℝ)^2) ≤ s)
    (hr : s ≤ 29/2) : ¬ Node s → 0 < p b false 0 s :=
  (compact_pair h hp b s hl hr).2

theorem signs (hb : B.correct) : SignInputs B (proofJet hb) :=
  let h := actual_law hb
  let hp := actual_tracks hb
  assemble_signs h hp (compact_check h hp) (short_check hb hp)

def comparisonKernel (hb : B.correct) : KernelData B :=
  (actual_law hb).data (signs hb)

/-- The original comparison input, including the prescribed diagonal. -/
theorem comparison (hb : B.correct) : Nonempty (Comparison B Real.sqrt) :=
  ⟨(comparisonKernel hb).comparison hb⟩

theorem positive (hb : B.correct) (X : Config ℝ) (a : Pt → ℝ) :
    0 ≤ quadratic X (fun x y => (exactKernel hb).H B (d2 x y)) a :=
  (actual_law hb).positive (signs hb) X a

theorem overlap_margin (hb : B.correct) {s : ℝ}
    (hl : (855/1000:ℝ)^2 ≤ s) (hr : s ≤ (131/100:ℝ)^2) :
    1/2000 ≤ s^4 * (lj (alpha B) s - (exactKernel hb).H B s + penal Real.sqrt (s/2)) := by
  rw [← Short.unweighted (actual_law hb) (s := s) (by linarith)]
  exact Short.overlap_from_support (actual_law hb) (actual_tracks hb) (signs hb).short hl hr

theorem sharp_bulk (hb : B.correct) : sharpBulk B :=
  finiteSharp realField hb packing_eleven ((comparisonKernel hb).comparison hb)

theorem energy_per_particle (hb : B.correct) {F : ℕ → ℝ}
    (hm : ∀ n, minimum B n (F n)) :
    Tendsto (fun n : ℕ => F n / n) atTop (𝓝 (eStar B)) := by
  obtain ⟨v,hv⟩ := thermodynamicLimit realField hb hm
  rw [← (bulkIff realField hb hm hv).mp (sharp_bulk hb)]
  simpa only [natR_real] using limit_iff.mp hv.2

/-- The third input of selection_three, with its quantifiers unchanged. -/
theorem selection_one
    (profiles : ∀ B : Bulk ℝ, B.correct → sharpBulk B → ∀ F : ℕ → ℝ,
      (∀ n, minimum B n (F n)) → ∀ S : Surface ℝ, S.correct B Real.sqrt →
      ProfilesAvailable B Real.sqrt S F) : RealTarget :=
  selection_two (fun _ hb => comparison hb) profiles

theorem selection_via_fields
    (fields : ∀ (B : Bulk ℝ) (hb : B.correct), sharpBulk B → ∀ F : ℕ → ℝ,
      (∀ n, minimum B n (F n)) → ∀ S : Surface ℝ, S.correct B Real.sqrt →
      Nonempty (Fields (comparisonKernel hb) S F)) : RealTarget :=
  selection_from_cells (fun _ hb => comparisonKernel hb) fields

end Interpolation

end PlanarLJ.Spectral
