import CapSliceTarget
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

variable {K : Set Pt} {y t : ℝ}

def left (K : Set Pt) (y : ℝ) := sInf (fiber K y)

/-- Compactness alone makes the left endpoint a measurable function.
The empty fibre has the default endpoint zero. -/
theorem left_measurable (hk : IsCompact K) : Measurable (left K) := by
  apply measurable_of_Iic
  intro t
  have hc : IsClosed {p : Pt | p.1 ≤ t} := isClosed_le continuous_fst continuous_const
  have he : left K ⁻¹' Set.Iic t =
      Prod.snd '' (K ∩ {p | p.1 ≤ t}) ∪
        ((Prod.snd '' K)ᶜ ∩ {_y : ℝ | (0:ℝ) ≤ t}) := by
    ext y
    change sInf (fiber K y) ≤ t ↔ _
    constructor
    · intro h
      by_cases hn : (fiber K y).Nonempty
      · exact Or.inl ⟨(_,y),⟨(fiber_compact hk y).sInf_mem hn,h⟩,rfl⟩
      rw [Set.not_nonempty_iff_eq_empty.mp hn,Real.sInf_empty] at h
      exact Or.inr ⟨fun h' => hn (project_iff.mp h'),h⟩
    rintro (⟨⟨x,y⟩,⟨hx,hx'⟩,rfl⟩|⟨hn,h⟩)
    · exact (csInf_le (fiber_compact hk y).bddBelow hx).trans hx'
    rw [Set.not_nonempty_iff_eq_empty.mp (mt project_iff.mpr hn),Real.sInf_empty]
    exact h
  rw [he]
  exact ((hk.inter_right hc).image continuous_snd).measurableSet.union
    ((hk.image continuous_snd).measurableSet.compl.inter
      (isClosed_le continuous_const continuous_const).measurableSet)

theorem along (hk : IsCompact K) (hc : Convex ℝ K) (ha : 0 < volume.real K)
    (hy : y ∈ Set.Icc (low K) (high K)) (ht : t ∈ Set.Icc 0 1) :
    (left K y + width K y*t,y) ∈ K := by
  have hn := fiber_nonempty hk hc (nonempty ha) hy
  change left K y + width K y*t ∈ fiber K y
  rw [fiber_segment hk hc hn]
  have hh := width_eq hk hc hn
  have hp := width_nonneg K y
  unfold left
  exact ⟨le_add_of_nonneg_right (mul_nonneg hp ht.1),
    by linarith only [hh,mul_le_of_le_one_right hp ht.2]⟩

end PlanarLJ.Cap.Slice
