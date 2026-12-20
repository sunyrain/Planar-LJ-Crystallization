import NumBox
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace LatticeBox

set_option maxRecDepth 40000
set_option maxHeartbeats 90000000

private theorem low6 : box (low 3 (10^20)) 192 = 637588155130196306068 := by decide +kernel
private theorem high6 : box (high 3 (10^20)) 192 = 637588155130196454292 := by decide +kernel

private theorem low12 : box (low 6 (10^20)) 64 = 600981392796610809498 := by decide +kernel
private theorem high12 : box (high 6 (10^20)) 64 = 600981392796610826138 := by decide +kernel

theorem z6_partial {B : Bulk ℝ} (hb : B.correct) :
    637588155130196306068 ≤ (10:ℝ)^20 * Zsum B.b 3 192 ∧
    (10:ℝ)^20 * Zsum B.b 3 192 ≤ 637588155130196454292 := by
  have h := encloseBox hb.2.1 192 3 (10^20)
  rw [box_eq,box_eq,low6,high6,natR_real,natR_real,natR_real] at h
  norm_num at h ⊢
  exact h

theorem z12_partial {B : Bulk ℝ} (hb : B.correct) :
    600981392796610809498 ≤ (10:ℝ)^20 * Zsum B.b 6 64 ∧
    (10:ℝ)^20 * Zsum B.b 6 64 ≤ 600981392796610826138 := by
  have h := encloseBox hb.2.1 64 6 (10^20)
  rw [box_eq,box_eq,low12,high12,natR_real,natR_real,natR_real] at h
  norm_num at h ⊢
  exact h

end LatticeBox

end Interpolation

end PlanarLJ.Spectral
