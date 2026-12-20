import NumRhs
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

def trialVector := both fun b => entries fun i => Hints.amount (Hints.seed b i)

namespace Hints

def seedB (b : Bool) (i : Slot) := scaled (seed b i) 0
def errB (b : Bool) (i : Slot) :=
  let v := foldR slots fun j => (entry i (idx j)).mul (seedB (!b) j)
  ((seedB b i).add v).sub (rhsB b i)

def checkTrial (b : Bool) :=
  slots.all (targetOK b) &&
  (BallR.frac 113996 100000).above (absSum (seedB b)) &&
  (BallR.frac 2 (10^8)).above (absSum (errB b))

variable {B : Bulk ℝ}

theorem seed_ok (b : Bool) (i : Slot) : (seedB b i).Holds (side b trialVector i) := by
  rw [trialVector,side_both,entries_apply]
  exact exact_hint _

theorem err_ok (hb : B.correct) (b : Bool) (i : Slot) (he : targetOK b i = true) :
    (errB b i).Holds (side b (couple (matrix B).T trialVector - (matrix B).rhs) i) := by
  have he' := sum_slots (fun j => (entry i (idx j)).mul (seedB (!b) j))
    (fun j => finiteKernel B.b i j * side (!b) trialVector j)
    (fun j => (finite_enclosed hb i j).mul (seed_ok _ _))
  rw [side_sub,couple_side,System.rhs,side_both]
  exact ((seed_ok b i).add he').sub (rhs_ok hb b i he)

theorem side_trial (hb : B.correct) (b : Bool) (he : checkTrial b = true) :
    ‖side b trialVector‖ ≤ 1.13996 ∧
    ‖side b (couple (matrix B).T trialVector - (matrix B).rhs)‖ ≤ 2/10^8 := by
  obtain ⟨hh,hr⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp hh
  rw [finite_norm,finite_norm]
  have hc : (BallR.frac 113996 100000).Holds 1.13996 := by
    norm_num [BallR.Holds,BallR.scale,BallR.frac]
  have hd : (BallR.frac 2 (10^8)).Holds (2/10^8) := by
    norm_num [BallR.Holds,BallR.scale,BallR.frac]
  exact ⟨(absSum_ok _ _ (seed_ok b)).le hc ht,(absSum_ok _ _ (fun i =>
    err_ok hb b i (List.all_eq_true.mp hs i (slots_mem i)))).le hd hr⟩

end Hints

end Interpolation

end PlanarLJ.Spectral
