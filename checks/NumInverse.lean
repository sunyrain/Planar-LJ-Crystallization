import NumRows
import NumWaves
import NumPreCheck
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Hints

variable {B : Bulk ℝ}

theorem read_entry (hb : B.correct) (i : Slot) {c : ℕ} (hc : c < 23)
    {f : ℤ → ℂ} (hf : ∀ j ∈ modes, (mode c j).Holds (f j)) :
    (entry i c).Holds
      (pointAct (early i.1) 0.54 i.2 B.b (if c = 22 then 0.34 else 0.54) f) := by
  refine BallR.Holds.cover ?_ (row_inside i hc)
  have hh {a : BallR} {k : ℝ} (h : a.Holds k)
      (hs : ∀ j ∈ modes, dualSafe (early i.1) τB a (freqB j) = true) :
      (rowAt i c a).Holds (pointAct (early i.1) 0.54 i.2 B.b k f) := by
    have he := sum_modes (fun j => (mode c j).mul (dualB (early i.1) τB i.2 a (freqB j)))
      (fun j => f j * dualAt (early i.1) 0.54 i.2 B.b k (gridFreq j))
      (fun j hj => (hf j hj).mul (dual_ok (early_mark _) (column_ok _ (row_safe i) hj).1
        hb h (freq_ok j) tau_ok i.2 (hs j hj)))
    exact he.re
  rw [row]
  split
  · exact hh sigma_ok fun _ hj => (column_ok _ (row_safe i) hj).2.2
  exact hh tau_ok fun _ hj => (column_ok _ (row_safe i) hj).2.1

theorem fixed_entry (hb : B.correct) (i : Slot) :
    (entry i 0).Holds (fastCol (early i.1) 0.54 i.2 B.b 0 false) :=
  read_entry hb i (by decide : 0 < 23) (f := fourier 0 false) fun _ hj => wave_zero hj

theorem principal_entry (hb : B.correct) (i : Slot) :
    (entry i 22).Holds (slowCol (early i.1) 0.54 i.2 B.b) :=
  read_entry hb i (by decide : 22 < 23) (f := coeff) fun _ hj => wave_principal hj

theorem finite_enclosed (hb : B.correct) : Enclosed (finiteKernel B.b) := by
  intro i j
  have hc := (label j).1
  have h := read_entry hb i (by omega : idx j < 23)
    (f := fourier (early j.1) j.2) fun _ hj => wave_slot j hj
  rw [if_neg hc.ne] at h
  exact h

end Hints

variable {B : Bulk ℝ}

/-- No numerical premise. The exact matrices use the amplitudes and
complex frequencies of the interpolant. -/
def inverseCertificate (hb : B.correct) : Split (matrix B).T :=
  Hints.split (Hints.finite_enclosed hb)

theorem finite_inverse (hb : B.correct) :
    IsUnit (1+(matrix B).T) ∧ IsUnit (1-(matrix B).T) ∧
    ∀ x : Seq₁ Slot, ‖mv (1+(matrix B).T)⁻¹ x‖ ≤ 16.16*‖x‖ ∧
      ‖mv (1-(matrix B).T)⁻¹ x‖ ≤ 3.89*‖x‖ :=
  let h := inverseCertificate hb
  ⟨h.plus.unit,h.minus.unit,fun x => ⟨h.plus.bound x,h.minus.bound x⟩⟩

end Interpolation

end PlanarLJ.Spectral
