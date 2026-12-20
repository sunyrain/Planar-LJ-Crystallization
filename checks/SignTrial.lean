import SignRates
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

open Hints

def exponent (B : Bulk ℝ) (flip fast : Bool) (i : ℤ) :=
  wRate flip B.b (pointRate fast) (gridFreq i)

def amplitude (B : Bulk ℝ) (b flip fast : Bool) (i : ℤ) :=
  modeTrial b flip fast i * wAmp flip B.b (pointRate fast) (gridFreq i)

def mixB (b : Bool) (i : ℤ) :=
  (BallC.smul cFixed (mode 0 i)).add
    (foldC slots fun k => BallC.smul (seedB b k) (mode (idx k) i))

def modeTrialB (b flip fast : Bool) (i : ℤ) :=
  let c := if flip then !b else b
  if fast then mixB c i else BallC.smul (signP c) (mode 22 i)

def freqParam (fast : Bool) (i : ℤ) := paramB (if fast then τB else σB) (freqB i)
def exponentB (flip fast : Bool) (i : ℤ) :=
  let z := freqParam fast i
  rateB σB (if flip then partnerB z else z)
def amplitudeB (b flip fast : Bool) (i : ℤ) :=
  (modeTrialB b flip fast i).mul (if flip then ampB (freqParam fast i) else BallC.one)

variable {B : Bulk ℝ} {i : ℤ}

theorem mix_ok (b : Bool) (hi : i ∈ modes) :
    (mixB b i).Holds (modeMix (side b trialVector) i) := by
  apply ((wave_zero hi).smul cFixed_ok).add
  rw [← slots_set]
  exact foldC_sum slots_ok _ _ fun k _ => (wave_slot k hi).smul (seed_ok _ _)

theorem modeTrial_ok (b flip fast : Bool) (hi : i ∈ modes) :
    (modeTrialB b flip fast i).Holds (modeTrial b flip fast i) := by
  cases fast
  · exact (wave_principal hi).smul (signP_ok _)
  exact mix_ok _ hi

theorem param_checked (fast : Bool) (hi : i ∈ modes) :
    paramSafe (freqParam fast i) = true := by
  have he : freqs.all (fun k => paramSafe (freqParam fast k)) = true := by
    cases fast <;> decide +kernel
  exact List.all_eq_true.mp he _ (by rwa [← List.mem_toFinset,freqs_set])

theorem param_freq (fast : Bool) (i : ℤ) :
    (freqParam fast i).Holds (pointRate fast-Complex.I*gridFreq i) := by
  cases fast
  · exact param_ok sigma_ok (freq_ok i)
  exact param_ok tau_ok (freq_ok i)

theorem exponent_ok (hb : B.correct) (flip fast : Bool) (hi : i ∈ modes) :
    (exponentB flip fast i).Holds (exponent B flip fast i) := by
  cases flip
  · exact rate_ok sigma_ok (param_freq fast i)
  exact rate_ok sigma_ok (partner_ok hb (param_freq fast i) (param_checked fast hi))

theorem amplitude_ok (hb : B.correct) (b flip fast : Bool) (hi : i ∈ modes) :
    (amplitudeB b flip fast i).Holds (amplitude B b flip fast i) := by
  apply (modeTrial_ok b flip fast hi).mul
  cases flip
  · exact BallC.has_one
  exact amp_ok hb (param_freq fast i) (param_checked fast hi)

theorem exponent_range (hb : B.correct) (flip fast : Bool) (hi : i ∈ modes) :
    ‖exponent B flip fast i‖ ≤ 14 ∧ (exponent B flip fast i).re ≤ 0 := by
  have hf := freq_band hi
  cases flip <;> cases fast
  · have hh := (direct_caps B.b hf).1
    exact ⟨hh.1.trans (by norm_num),hh.2⟩
  · have hh := (direct_caps B.b hf).2
    exact ⟨hh.1.trans (by norm_num),hh.2.trans (by norm_num)⟩
  · have hh := (slow_dual_caps hb hf).2
    exact ⟨hh.1,hh.2.trans (by norm_num)⟩
  have hh := (fast_dual_caps hb hf).2
  exact ⟨hh.1.trans (by norm_num),hh.2.trans (by norm_num)⟩

theorem trialTerm_eq (B : Bulk ℝ) (b flip fast : Bool) (i : ℤ) (j : ℕ) (s : ℝ) :
    trialTerm B b flip fast i j s =
      (amplitude B b flip fast i * (exponent B flip fast i)^j *
        Complex.exp (exponent B flip fast i*s)).re := by
  simp only [trialTerm,wAtom,jetAtom,amplitude,exponent,mul_assoc]

end Interpolation

end PlanarLJ.Spectral
