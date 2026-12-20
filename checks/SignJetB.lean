import SignTrial
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

def termJetB (b flip fast : Bool) (i : ℤ) (j : ℕ) (c : BallR) :=
  let z := exponentB flip fast i
  let a := amplitudeB b flip fast i
  ((a.mul (BallC.smul c z).exp).mul (z.power j)).re

def partJetB (b flip fast : Bool) (j : ℕ) (c : BallR) :=
  foldR freqs fun i => termJetB b flip fast i j c

def fourParts (cut : Bool) (f : Bool → Bool → BallR) :=
  ((f false true).add (if cut then BallR.constant 0 else f false false)).add
    ((f true true).add (f true false))

def trigJetB (b cut : Bool) (j : ℕ) (c : BallR) :=
  let u := fourParts cut (fun m f => partJetB b m f j c)
  if b then u else u.neg

variable {B : Bulk ℝ} {s : ℝ} {c : BallR}

theorem termJet_ok (hb : B.correct) (b flip fast : Bool) {i : ℤ} (hi : i ∈ modes)
    (j : ℕ) (hs : |s| ≤ 30) (hc : c.Holds s) :
    (termJetB b flip fast i j c).Holds (trialTerm B b flip fast i j s) := by
  have hz := exponent_ok hb flip fast hi
  have hu : ‖(s:ℂ)*exponent B flip fast i‖ ≤ 512 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul hs (exponent_range hb flip fast hi).1 (norm_nonneg _)
      (by norm_num)).trans (by norm_num)
  have he := (hz.smul hc).exp hu
  rw [mul_comm (s:ℂ)] at he
  rw [trialTerm_eq,mul_right_comm]
  exact (((amplitude_ok hb b flip fast hi).mul he).mul (hz.power j)).re

theorem partJet_ok (hb : B.correct) (b flip fast : Bool) (j : ℕ) (hs : |s| ≤ 30)
    (hc : c.Holds s) : (partJetB b flip fast j c).Holds (trialPart B b flip fast j s) :=
  sum_modes_real _ (fun i => trialTerm B b flip fast i j s)
    (fun _ hi => termJet_ok hb b flip fast hi j hs hc)

theorem trigJet_ok (hb : B.correct) (b cut : Bool) (j : ℕ) (hs : |s| ≤ 30)
    (hc : c.Holds s) : (trigJetB b cut j c).Holds (trigModel B b cut j s) := by
  have h : (if cut then BallR.constant 0 else partJetB b false false j c).Holds
      (if cut then 0 else trialPart B b false false j s) := by
    split
    · exact BallR.zero
    exact partJet_ok hb _ _ _ _ hs hc
  have he := ((partJet_ok hb b false true j hs hc).add h).add
    ((partJet_ok hb b true true j hs hc).add (partJet_ok hb b true false j hs hc))
  cases b
  · simp only [trigModel,sign,Bool.false_eq_true,if_false,neg_one_mul]
    exact he.neg
  simp only [trigModel,sign,if_true,neg_neg,one_mul]
  exact he

end Interpolation

end PlanarLJ.Spectral
