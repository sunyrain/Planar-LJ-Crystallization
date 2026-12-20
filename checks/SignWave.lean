import SignWaveBranch
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

open Wave
variable {B : Bulk ℝ}

/-- The cut removes the same direct polynomial from the exact expansion
and from its trial sum. Thus a single error envelope controls both. -/
def toneJet (hb : B.correct) (b cut : Bool) (j : ℕ) (s : ℝ) :=
  -sign b * (branch hb b false j s + branch hb b true j s -
    (if cut then trialPart B b false false j s else 0))

theorem toneJet_zero (hb : B.correct) (b cut : Bool) {s : ℝ} (_hs : 0 < s) :
    toneJet hb b cut 0 s = tone hb b cut s := by
  cases cut <;> cases b <;>
    simp only [toneJet,tone,branch,jet_zero,slow_zero,slow,sign,Bool.not_false,
      Bool.not_true,Bool.false_eq_true,if_false,if_true] <;> ring

theorem toneJet_diff (hb : B.correct) (b cut : Bool) (j : ℕ) {s : ℝ} (_hs : 0 < s) :
    HasDerivAt (toneJet hb b cut j) (toneJet hb b cut (j+1) s) s := by
  have hd : HasDerivAt (fun t => if cut then trialPart B b false false j t else (0:ℝ))
      (if cut then trialPart B b false false (j+1) s else 0) s := by
    cases cut
    · exact hasDerivAt_const _ _
    exact trial_diff _ _ _ _ _ _
  exact (((branch_diff hb b false j s).add (branch_diff hb b true j s)).sub hd).const_mul _

theorem tone_error (hb : B.correct) (b cut : Bool) {j : ℕ} (hj : j ≤ 2)
    {s : ℝ} (hs : 0 < s) :
    |toneJet hb b cut j s - trigModel B b cut j s| ≤ waveError s j := by
  have he : toneJet hb b cut j s - trigModel B b cut j s =
      -sign b * ((branch hb b false j s - trialBranch B b false j s) +
        (branch hb b true j s - trialBranch B b true j s)) := by
    cases cut <;> simp only [toneJet,trigModel,trialBranch,Bool.false_eq_true,if_false,if_true] <;>
      ring
  rw [he,abs_mul,abs_neg,Laplace.sign_abs,one_mul]
  apply ((abs_add_le _ _).trans (add_le_add (branch_bound hb b false hj hs.le)
    (branch_bound hb b true hj hs.le))).trans
  unfold waveError
  exact le_of_eq (by ring)

end Interpolation

end PlanarLJ.Spectral
