import NumHints
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Hints

/- One block for each pair of jet rows keeps the peak memory of
the kernel independent of the number of blocks. -/
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000

def checkPair (i : Fin 10) := rowCheck (i,false) && rowCheck (i,true)

private theorem at0 : checkPair 0 = true := by decide +kernel
private theorem at1 : checkPair 1 = true := by decide +kernel
private theorem at2 : checkPair 2 = true := by decide +kernel
private theorem at3 : checkPair 3 = true := by decide +kernel
private theorem at4 : checkPair 4 = true := by decide +kernel
private theorem at5 : checkPair 5 = true := by decide +kernel
private theorem at6 : checkPair 6 = true := by decide +kernel
private theorem at7 : checkPair 7 = true := by decide +kernel
private theorem at8 : checkPair 8 = true := by decide +kernel
private theorem at9 : checkPair 9 = true := by decide +kernel

theorem rows_checked (i : Slot) : rowCheck i = true := by
  rcases i with ⟨i,d⟩
  have h : checkPair i = true := by
    fin_cases i
    · exact at0
    · exact at1
    · exact at2
    · exact at3
    · exact at4
    · exact at5
    · exact at6
    · exact at7
    · exact at8
    · exact at9
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
  cases d
  · exact h₀
  exact h₁

theorem row_safe (i : Slot) : columnOK i = true :=
  (Bool.and_eq_true_iff.mp (rows_checked i)).1

theorem row_inside (i : Slot) {c : ℕ} (hc : c < 23) :
    (row i c).inside (entry i c) = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp (rows_checked i)).2 c (List.mem_range.mpr hc)

end Hints

end Interpolation

end PlanarLJ.Spectral
