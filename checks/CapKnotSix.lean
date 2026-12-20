import CapKnotRank
import CapSlice
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Knothe
open Smooth Quant Slice
open Body
open scoped ContDiff

variable {E K : Set Pt} {g l : ℝ → ℝ} {a b τ : ℝ} {w : Pt → ℝ}
  {T L R : Pt → Pt} {u v : Pt} {t : ℝ}

def wall (y : ℝ) := Real.sqrt 3 * |y|

def sectorDraw (K : Set Pt) : Pt → Pt :=
  draw (width (K ∩ sector)) wall (-(reach K/2)) (reach K/2)

theorem sector_goal (hk : Hex K) :
    Goal (K ∩ sector) (width (K ∩ sector)) wall (-(reach K/2)) (reach K/2) := by
  refine ⟨hk.sector_target,hk.width_continuous.measurable,
    measurable_const.mul continuous_abs.measurable,hk.sector_compact.isBounded,?_⟩
  intro y hy t ht
  exact hk.mem_iff.mpr ⟨abs_le.mpr hy,
    le_add_of_nonneg_right (mul_nonneg (width_nonneg _ _) ht.1),
    add_le_add_left (mul_le_of_le_one_right (width_nonneg _ _) ht.2) _⟩

namespace Fan.Equal
variable {C : Fan} (h : C.Equal E)
include h

/-- Only the common source partition is used here. Neither the partition
nor either rank depends on the selected target body. -/
theorem draw_drives (hg : Goal (K ∩ sector) g l a b)
    (ht : 0 < τ) (he : (∫ y, g y) = τ^2 * (volume.real E / 6)) :
    Drives E τ (C.field E (draw g l a b)) := by
  let F := fun i => transport (C.localSet E i) g l a b
  have hs (i : Index) (p : Pt) : F i p ∈ sector := (hg.mem (h.source i) p).2
  apply Fan.paste_drives (C:=C) hs
  intro i
  exact hg.drives (h.source i) ht (by rw [h.area,he])

theorem draw_mem (hs : Symmetric K) (hg : Goal (K ∩ sector) g l a b) (p : Pt) :
    C.field E (draw g l a b) p ∈ K :=
  (C.field_mem hs).mpr (hg.draw_mem (h.ranks_mem p).1).1

theorem drives (hk : Hex K) (ht : 0 < τ) (he : volume.real K = τ^2 * volume.real E) :
    Drives E τ (C.field E (sectorDraw K)) :=
  h.draw_drives (sector_goal hk) ht (by rw [hk.sector_mass,he]; ring)

theorem mem (hk : Hex K) (p : Pt) : C.field E (sectorDraw K) p ∈ K :=
  h.draw_mem hk.symmetric (sector_goal hk) p

theorem lipschitz {K' : Set Pt} {c : ℝ}
    (hh : ∀ r : Pt, r.1 ∈ Set.Icc (0:ℝ) 1 → r.2 ∈ Set.Icc (0:ℝ) 1 →
      Real.sqrt (norm2 (sectorDraw K r - sectorDraw K' r)) ≤ c) (p : Pt) :
    Real.sqrt (norm2 (C.field E (sectorDraw K) p - C.field E (sectorDraw K') p)) ≤ c := by
  rw [C.field_sub]
  exact hh _ (h.ranks_mem p).1 (h.ranks_mem p).2

end Fan.Equal

end PlanarLJ.Cap.Knothe
