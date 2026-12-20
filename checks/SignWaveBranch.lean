import SignWaveTrial
import SignRates
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Wave

variable {B : Bulk ℝ} {A : ℝ}

def branch (hb : B.correct) (b flip : Bool) (j : ℕ) (s : ℝ) :=
  let c := if flip then !b else b
  jet (part B (fastSolution hb) (tailSolution hb) c).band B.b flip j s / unitCost B

def trialBranch (B : Bulk ℝ) (b flip : Bool) (j : ℕ) (s : ℝ) :=
  trialPart B b flip true j s + trialPart B b flip false j s

theorem branch_diff (hb : B.correct) (b flip : Bool) (j : ℕ) (s : ℝ) :
    HasDerivAt (branch hb b flip j) (branch hb b flip (j+1) s) s :=
  (jet_diff _ hb flip j s).div_const _

theorem point_change (hb : B.correct) (b : Bool) (f : ℝ → ℝ → ℂ)
    (ha : 0 ≤ A) (h : ∀ i : Mode, ‖f 0.54 (gridFreq i)‖ ≤ A) :
    |pointTrace f true (modeMix (side b (fastSolution hb))) -
      pointTrace f true (modeMix (side b trialVector))| ≤ 73/10^6 * A := by
  let u := modeMix (side b (fastSolution hb))
  let v := modeMix (side b trialVector)
  apply le_trans _ (mul_le_mul_of_nonneg_right (spectrum_error hb b) ha)
  rw [pointTrace,pointTrace,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  change |(u i*f 0.54 (gridFreq i)).re - (v i*f 0.54 (gridFreq i)).re| ≤ _
  rw [← Complex.sub_re,← sub_mul]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

theorem branch_bound (hb : B.correct) (b flip : Bool) {j : ℕ} (hj : j ≤ 2)
    {s : ℝ} (hs : 0 ≤ s) :
    |branch hb b flip j s - trialBranch B b flip j s| ≤
      73/10^6 * fastPrice flip s j + 5/10^10 * 123 * slowPrice flip s j := by
  let c := if flip then !b else b
  let f := test flip B.b j s
  let x := side c (fastSolution hb)
  let w := side c (tailSolution hb)
  let u := unitCost B
  let W := family u c x w
  have hu : 0 < u := unit_pos hb
  have h0 : |(0:ℝ)| ≤ 5/6 := by norm_num
  have ha := (norm_nonneg _).trans (fast_price_band hb flip hs hj h0)
  have hc := (norm_nonneg _).trans (slow_price hb flip hs j h0)
  have h₁ := point_change hb c f ha (fast_price hb flip hs hj)
  have h₂ := tail_trace_bound (test_cont flip hb.1 j s) hc
    (fun _ ht => slow_price hb flip hs j ht) hu c x w
  have h₃ : ‖w‖ ≤ 5/10^10 := (side_errors hb c).2
  have he : branch hb b flip j s - trialBranch B b flip j s =
      (pointTrace f true (modeMix x) - pointTrace f true (modeMix (side c trialVector))) +
        tailTrace f W / u := by
    change jet W.band B.b flip j s / u -
      (pointTrace f true (modeMix (side c trialVector)) +
        pointTrace f false (fun i => ↑(slow c) * coeff i)) = _
    rw [series_jet hb W]
    change (row f (family u c x w) 0 + row f (family u c x w) 1 + tailTrace f W) / u - _ = _
    rw [point_rows,add_div,mul_div_cancel_left₀ _ hu.ne']
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  exact add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₃ (by norm_num)) hc))

end Wave

end Interpolation

end PlanarLJ.Spectral
