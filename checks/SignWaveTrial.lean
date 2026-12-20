import SignWaveTail
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Wave

theorem trialTerm_diff (B : Bulk ℝ) (b flip fast : Bool) (i : ℤ) (j : ℕ) (s : ℝ) :
    HasDerivAt (trialTerm B b flip fast i j) (trialTerm B b flip fast i (j+1) s) s := by
  let k := pointRate fast
  have hd := ((jetAtom_diff (wRate flip B.b k (gridFreq i)) j s).const_mul
    (wAmp flip B.b k (gridFreq i))).const_mul (modeTrial b flip fast i)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd

theorem trial_diff (B : Bulk ℝ) (b flip fast : Bool) (j : ℕ) (s : ℝ) :
    HasDerivAt (trialPart B b flip fast j) (trialPart B b flip fast (j+1) s) s :=
  HasDerivAt.fun_sum fun (i : Mode) _ => trialTerm_diff B b flip fast i j s

theorem trigModel_diff (B : Bulk ℝ) (b cut : Bool) (j : ℕ) (s : ℝ) :
    HasDerivAt (trigModel B b cut j) (trigModel B b cut (j+1) s) s := by
  have hd : HasDerivAt (fun t => if cut then (0:ℝ) else trialPart B b false false j t)
      (if cut then (0:ℝ) else trialPart B b false false (j+1) s) s := by
    cases cut
    · exact trial_diff _ _ _ _ _ _
    exact hasDerivAt_const _ _
  exact (((trial_diff B b false true j s).add hd).add
    ((trial_diff B b true true j s).add (trial_diff B b true false j s))).const_mul _

theorem slow_zero (B : Bulk ℝ) (b : Bool) (s : ℝ) :
    trialPart B b false false 0 s = slow b * principal s := by
  have he (i : ℤ) : wRate false B.b 0.34 (gridFreq i) = phi (gridFreq i) := by
    simp only [wRate,Bool.false_eq_true,if_false,phi,Complex.ofReal_mul]
    ring
  have hf : ∑ i : Mode, coeff i * phase (gridFreq i) s = (principal s:ℂ) := by
    rw [principal_spectrum.choose_spec,← Finset.sum_coe_sort modes]
    rfl
  simp only [trialPart,trialTerm,modeTrial,wAtom,wAmp,jetAtom,pointRate,Bool.false_eq_true,
    if_false,he,pow_zero,one_mul,← Complex.re_sum,mul_assoc,← Finset.mul_sum]
  change (↑(slow b)*(∑ i : Mode, coeff i * phase (gridFreq i) s)).re = _
  rw [hf,Complex.re_ofReal_mul,Complex.ofReal_re]

end Wave

end Interpolation

end PlanarLJ.Spectral
