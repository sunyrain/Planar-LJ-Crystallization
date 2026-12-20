import CapLabelSum
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Stokes

variable {X : Config ℝ} {f : Pt → ℝ}

private theorem slices (hw : Wide X) (N : ℕ) (p : Pt)
    (φ : Pt → ℝ) (hφ : φ origin = 0) (x : Pt) :
    φ (label Real.sqrt N p X x) * f x = ∑ t ∈ triples X,
      (openFace N p t.1 t.2.1 t.2.2).indicator
        (fun y => φ (sixth (csub t.2.1 t.1)) * f y) x := by
  classical
  simpa only [Set.indicator] using
    label_sum_map (fun y => φ y * f x) (by simp [hφ]) hw N p x

theorem label_integrable (hw : Wide X) (N : ℕ) (p : Pt) (hf : Integrable f)
    (φ : Pt → ℝ) (hφ : φ origin = 0) :
    Integrable (fun x => φ (label Real.sqrt N p X x) * f x) := by
  simp_rw [slices hw N p φ hφ]
  exact integrable_finset_sum _ fun t _ =>
    (hf.const_mul _).indicator (openFace_measurable _ _ _ _ _)

theorem label_integral (hw : Wide X) (N : ℕ) (p : Pt) (hf : Integrable f)
    (φ : Pt → ℝ) (hφ : φ origin = 0) :
    (∫ x, φ (label Real.sqrt N p X x) * f x) =
      ∑ t ∈ triples X, φ (sixth (csub t.2.1 t.1)) * ∫ x in openFace N p t.1 t.2.1 t.2.2, f x := by
  simp_rw [slices hw N p φ hφ]
  rw [integral_finset_sum]
  · simp only [integral_indicator (openFace_measurable _ _ _ _ _),integral_const_mul]
  intro t _
  exact (hf.const_mul _).indicator (openFace_measurable _ _ _ _ _)

theorem sum_integral_le (hw : Wide X) (N : ℕ) (p : Pt) (hf : Integrable f)
    (hpos : ∀ x, 0 ≤ f x) :
    (∑ t ∈ triples X, ∫ x in openFace N p t.1 t.2.1 t.2.2, f x) ≤ ∫ x, f x := by
  classical
  let g := fun t : Triple => (openFace N p t.1 t.2.1 t.2.2).indicator f
  have hi : ∀ t ∈ triples X, Integrable (g t) :=
    fun _ _ => hf.indicator (openFace_measurable _ _ _ _ _)
  simp_rw [← integral_indicator (openFace_measurable _ _ _ _ _)]
  rw [← integral_finset_sum _ hi]
  apply integral_mono (integrable_finset_sum _ hi) hf
  intro x
  change (∑ i ∈ triples X, g i x) ≤ f x
  by_cases h : ∃ t ∈ triples X, x ∈ openFace N p t.1 t.2.1 t.2.2
  · obtain ⟨t,ht,hx⟩ := h
    rw [Finset.sum_eq_single_of_mem _ ht]
    · exact (Set.indicator_of_mem hx f).le
    intro u hu hne
    exact Set.indicator_of_notMem (fun h' => hne (face_unique hw hu ht h' hx)) _
  rw [Finset.sum_eq_zero]
  · exact hpos x
  exact fun t ht => Set.indicator_of_notMem (fun hx => h ⟨t,ht,hx⟩) _

end Stokes

end PlanarLJ.Cap
