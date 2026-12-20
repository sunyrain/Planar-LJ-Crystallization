import NumHints
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Hints

/- All 23 trigonometric columns are reconstructed from their values.
Split the check into batches to limit the kernel's working memory. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem modes_checked : (List.range 23).all modeCheck = true := by
  change ([0,1,2,3,4] ++ [5,6,7,8,9] ++ [10,11,12,13,14] ++
    [15,16,17,18] ++ [19,20,21,22]).all modeCheck = true
  simp only [List.all_append,Bool.and_eq_true_iff]
  exact ⟨⟨⟨⟨by decide +kernel,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,
    by decide +kernel⟩

theorem from_modes {c : ℕ} (hc : c < 23) {j : ℤ} (hj : j ∈ modes) :
    (rawMode c j).inside (mode c j) = true :=
  check_mode c (List.all_eq_true.mp modes_checked c (List.mem_range.mpr hc)) hj

theorem wave_slot (i : Slot) {j : ℤ} (hj : j ∈ modes) :
    (mode (idx i) j).Holds (fourier (early i.1) i.2 j) := by
  obtain ⟨h₁,h₂,h₃⟩ := label i
  have he := from_modes (show idx i < 23 by omega) hj
  rw [rawMode,if_neg h₁.ne,h₂,h₃] at he
  exact (fastMode_ok (early_data _).2.2 i.2 j).cover he

theorem wave_zero {j : ℤ} (hj : j ∈ modes) : (mode 0 j).Holds (fourier 0 false j) :=
  (fastMode_ok (by decide : (0:ℤ) ∈ residues) false j).cover (from_modes (by decide : 0 < 23) hj)

theorem wave_principal {j : ℤ} (hj : j ∈ modes) : (mode 22 j).Holds (coeff j) :=
  (slowMode_ok hj).cover (from_modes (by decide : 22 < 23) hj)

end Hints

end Interpolation

end PlanarLJ.Spectral
