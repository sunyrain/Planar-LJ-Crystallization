import SignLapMoment
import SignLapSeries
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

open Laplace

/-- Point values for all derivative orders. Only the two initial
moments depend on the chosen continued-fraction depth. -/
def lapJetB (b : Bool) (j : ℕ) (a : BallR) (depth : ℕ) : Bool × BallR :=
  let u := initMoment (pA b) a depth
  let v := initMoment (pC b) a depth
  let t := edgeB.mul a
  let r := (reducePair (pA b) a u.2 j).1
  let w := (reducePair (pC b) a v.2 j).1
  (u.1 && v.1 && t.safe && a.apart, t.exp.mul ((coreA.mul r).sub (coreC.mul w)))

/-- A left-endpoint bound, valid up to infinity. Differentiation merely
shifts the two moment indices in this positive envelope. -/
def lapBoundB (b : Bool) (j : ℕ) (a : BallR) (depth : ℕ) : Bool × BallR :=
  let u := initMoment (pA b-j) a depth
  let v := initMoment (pC b-j) a depth
  let t := edgeB.mul a
  (u.1 && v.1 && t.safe,
    ((qScaleB.power j).mul t.exp).mul ((coreA.mul u.2).add (coreC.mul v.2)))

variable {B : Bulk ℝ}

theorem lapJet_ok (hb : B.correct) (b : Bool) (j : ℕ) {a : BallR} {s : ℝ} {depth : ℕ}
    (hs : 0 < s) (ha : a.Holds s) (he : (lapJetB b j a depth).1 = true) :
    (lapJetB b j a depth).2.Holds (lapJet B b j s) := by
  simp only [lapJetB,Bool.and_eq_true_iff] at he
  obtain ⟨⟨⟨hu,hv⟩,ht⟩,hd⟩ := he
  have hr := (pair_ok hb _ j hs ha hd (init_ok hb _ hs ha hu)).1
  have hw := (pair_ok hb _ j hs ha hd (init_ok hb _ hs ha hv)).1
  have hc := (((edge_ok hb).mul ha).checked ht).mul
    (((coreA_ok hb).mul hr).sub ((coreC_ok hb).mul hw))
  rw [reducedJ,reducedJ,mul_sub,← mul_div_assoc (a₀ B),← mul_div_assoc (c₀ B),
    mul_div_cancel₀ _ (Real.exp_pos _).ne',mul_div_cancel₀ _ (Real.exp_pos _).ne'] at hc
  exact hc

theorem lapBound_ok (hb : B.correct) (b : Bool) (j : ℕ) {a : BallR} {s x : ℝ} {depth : ℕ}
    (hs : 0 < s) (hx : s ≤ x) (ha : a.Holds s) (he : (lapBoundB b j a depth).1 = true) :
    |lapJet B b j x| ≤ BallR.grid (lapBoundB b j a depth).2.mag := by
  simp only [lapBoundB,Bool.and_eq_true_iff] at he
  obtain ⟨⟨hu,hv⟩,ht⟩ := he
  apply (lapJet_le hb b j hs hx).trans
  exact BallR.upper ((((qScale_ok hb).power j).mul (((edge_ok hb).mul ha).checked ht)).mul
    (((coreA_ok hb).mul (init_ok hb _ hs ha hu)).add ((coreC_ok hb).mul (init_ok hb _ hs ha hv))))

end Interpolation

end PlanarLJ.Spectral
