import NumDual
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

def fastEntry (i : Slot) (a : ℤ) (e : Bool) :=
  (foldC freqs fun j => (fastModeB a e j).mul
    (dualB (early i.1) τB i.2 τB (freqB j))).re

def slowEntry (i : Slot) :=
  (foldC freqs fun j => (slowModeB j).mul
    (dualB (early i.1) τB i.2 σB (freqB j))).re

def columnOK (i : Slot) :=
  nodeSafe (early i.1) && freqs.all (fun j =>
    dualSafe (early i.1) τB τB (freqB j) && dualSafe (early i.1) τB σB (freqB j))

theorem column_ok (i : Slot) (h : columnOK i = true) {j : ℤ} (hj : j ∈ modes) :
    nodeSafe (early i.1) = true ∧ dualSafe (early i.1) τB τB (freqB j) = true ∧
      dualSafe (early i.1) τB σB (freqB j) = true := by
  obtain ⟨he,hs⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨he,Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs j
    (by rwa [← List.mem_toFinset,freqs_set]))⟩

variable {B : Bulk ℝ}

theorem fastEntry_ok (hb : B.correct) {i : Slot} (h : columnOK i = true)
    {a : ℤ} (ha : a ∈ residues) (e : Bool) :
    (fastEntry i a e).Holds (fastCol (early i.1) 0.54 i.2 B.b a e) := by
  have ht := sum_modes (fun j => (fastModeB a e j).mul
    (dualB (early i.1) τB i.2 τB (freqB j)))
    (fun j => fourier a e j * dualAt (early i.1) 0.54 i.2 B.b 0.54 (gridFreq j))
    (fun j hj => (fastMode_ok ha e j).mul
      (dual_ok (early_mark _) (column_ok _ h hj).1 hb tau_ok (freq_ok j) tau_ok i.2
        (column_ok _ h hj).2.1))
  exact ht.re

theorem slowEntry_ok (hb : B.correct) {i : Slot} (h : columnOK i = true) :
    (slowEntry i).Holds (slowCol (early i.1) 0.54 i.2 B.b) := by
  have ht := sum_modes (fun j => (slowModeB j).mul
    (dualB (early i.1) τB i.2 σB (freqB j)))
    (fun j => coeff j * dualAt (early i.1) 0.54 i.2 B.b 0.34 (gridFreq j))
    (fun j hj => (slowMode_ok hj).mul
      (dual_ok (early_mark _) (column_ok _ h hj).1 hb sigma_ok (freq_ok j) tau_ok i.2
        (column_ok _ h hj).2.2))
  exact ht.re

def tableEntry (i j : Slot) := fastEntry i (early j.1) j.2

theorem tableEntry_ok (hb : B.correct) {i : Slot} (h : columnOK i = true) (j : Slot) :
    (tableEntry i j).Holds (finiteKernel B.b i j) :=
  fastEntry_ok hb h (early_data j.1).2.2 j.2

end Interpolation

end PlanarLJ.Spectral
