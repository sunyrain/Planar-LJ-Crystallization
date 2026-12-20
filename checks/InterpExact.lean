import InterpTarget
import NumSource
import NumVariation
import NumTrialCheck
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {B : Bulk ℝ}

/-- All data for the infinite system are now consequences of the
bulk identities. The trial vector need not solve a single row exactly. -/
def certified (hb : B.correct) : (matrix B).Bounds where
  inverse := inverseCertificate hb
  trial := trialVector
  radius := 2/10^8
  residual := trial_error hb
  size := trial_size hb
  finite := finite_bound hb
  tail := tail_bound hb
  repeats := repeats_bound B
  exchange := exchange_bound hb
  source := source_bound hb

def fastSolution (hb : B.correct) := (certified hb).solution.x
def tailSolution (hb : B.correct) := (certified hb).solution.w
def exactKernel (hb : B.correct) := interpolant (certified hb)

theorem interpolation (hb : B.correct) : ∃! p : Twin Slot × Twin Tail, Fits B p.1 p.2 :=
  interpolant_unique hb (certified hb)

theorem exact_system (hb : B.correct) :
    (matrix B).Solves (fastSolution hb) (tailSolution hb) :=
  (certified hb).solution.equations

theorem exact_rows (hb : B.correct) : Fits B (fastSolution hb) (tailSolution hb) :=
  (fits_iff _ _ hb (certified hb)).mp (exact_system hb)

theorem exact_contacts (hb : B.correct) : ContactsAt B (exactKernel hb) :=
  interpolant_contacts hb (certified hb)

theorem exact_errors (hb : B.correct) :
    ‖fastSolution hb - splitSolve (matrix B).T (matrix B).rhs‖ < 3.77/10^6 ∧
    ‖fastSolution hb - trialVector‖ < 4.171/10^6 ∧
    ‖tailSolution hb‖ < 5/10^10 := by
  refine ⟨(certified hb).solution.fast,?_,(certified hb).solution.tail⟩
  apply lt_of_lt_of_le (certified hb).solution.trial
  change 3.77/10^6 + (16.16+3.89)*(2/10^8) ≤ (4.171:ℝ)/10^6
  norm_num

theorem side_errors (hb : B.correct) (b : Bool) :
    ‖side b (fastSolution hb) - side b trialVector‖ ≤ 4.171/10^6 ∧
    ‖side b (tailSolution hb)‖ ≤ 5/10^10 := by
  obtain ⟨_,hx,hw⟩ := exact_errors hb
  rw [← side_sub]
  exact ⟨(side_le _ _).trans hx.le,(side_le _ _).trans hw.le⟩

theorem comparison_of_tests (hb : B.correct) (h : Tests B (exactKernel hb)) :
    Nonempty (Comparison B Real.sqrt) :=
  comparison_of_interpolation hb ⟨⟨certified hb,h⟩⟩

theorem selection_from_tests
    (tests : ∀ B : Bulk ℝ, ∀ hb : B.correct, Tests B (exactKernel hb))
    (profiles : ∀ B : Bulk ℝ, B.correct → sharpBulk B → ∀ F : ℕ → ℝ,
      (∀ n, minimum B n (F n)) → ∀ S : Surface ℝ, S.correct B Real.sqrt →
      ProfilesAvailable B Real.sqrt S F) : RealTarget :=
  selection_two (fun B hb => comparison_of_tests hb (tests B hb)) profiles

end Interpolation

end PlanarLJ.Spectral
