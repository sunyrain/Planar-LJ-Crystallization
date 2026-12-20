import SignStability
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- All scalar inequalities use units of 12d and the same weight exp(rate*s).
The cut version omits only the direct slow trigonometric polynomial. -/
def gapNorm (B : Bulk ℝ) (K : Kernel) (b cut : Bool) (s : ℝ) :=
  (if b then weightedDual (K.V B) s else direct B (K.H B) rate 0 s) / unitCost B -
    (if cut then slowP*principal s else 0)

def mainLap (B : Bulk ℝ) (b : Bool) (s : ℝ) :=
  sign b * Real.exp (rate*s) * Laplace.ljPart B b 0 s

def tone {B : Bulk ℝ} (hb : B.correct) (b cut : Bool) (s : ℝ) :=
  let W := fun c => part B (fastSolution hb) (tailSolution hb) c
  (-sign b) * Real.exp (rate*s)/unitCost B * ((W b).band.U s + (W (!b)).band.V B.b s) -
    (if cut then slowP*principal s else 0)

def wRate (flip : Bool) (β k t : ℝ) : ℂ :=
  let z := (k:ℂ) - Complex.I*t
  ↑Real.pi * (↑(0.34:ℝ) - if flip then partner β z else z)

def wAmp (flip : Bool) (β k t : ℝ) : ℂ :=
  if flip then 1/((β:ℂ)*(k-Complex.I*t)) else 1

def jetAtom (z : ℂ) (j : ℕ) (s : ℝ) := z^j * Complex.exp (z*s)

def wAtom (flip : Bool) (β k t : ℝ) (j : ℕ) (s : ℝ) :=
  wAmp flip β k t * jetAtom (wRate flip β k t) j s

def modeTrial (b flip fast : Bool) (i : ℤ) : ℂ :=
  let c := if flip then !b else b
  if fast then modeMix (side c trialVector) i else ↑(slow c)*coeff i

def trialTerm (B : Bulk ℝ) (b flip fast : Bool) (i : ℤ) (j : ℕ) (s : ℝ) :=
  (modeTrial b flip fast i * wAtom flip B.b (pointRate fast) (gridFreq i) j s).re

def trialPart (B : Bulk ℝ) (b flip fast : Bool) (j : ℕ) (s : ℝ) :=
  ∑ i : Mode, trialTerm B b flip fast i j s

def trigModel (B : Bulk ℝ) (b cut : Bool) (j : ℕ) (s : ℝ) :=
  -sign b * ((trialPart B b false true j s +
    (if cut then 0 else trialPart B b false false j s)) +
    (trialPart B b true true j s + trialPart B b true false j s))

def fastPrice (flip : Bool) (s : ℝ) (j : ℕ) :=
  if flip then (if 0.7 ≤ s then 1.3*4^j else 2.14*6.7^j)*Real.exp (-1.22*s)
  else 2.7^j*Real.exp (-0.628*s)

def slowPrice (flip : Bool) (s : ℝ) (j : ℕ) :=
  if flip then 4*14^j*Real.exp (-0.6*s) else (2.62:ℝ)^j

def waveError (s : ℝ) (j : ℕ) :=
  (73/10^6)*(fastPrice false s j + fastPrice true s j) +
  (5/10^10)*123*(slowPrice false s j + slowPrice true s j)

abbrev ProfileJet := Bool → Bool → ℕ → ℝ → ℝ

def shortCurve (B : Bulk ℝ) (p : ProfileJet) (s : ℝ) :=
  s^5 * unitCost B * Real.exp (-rate*s) * (s*p false false 2 s +
    (2-2*rate*s)*p false false 1 s + (rate^2*s-2*rate)*p false false 0 s) -
    36*(6*s-35/2*Real.sqrt s+12)

def overlapGap (B : Bulk ℝ) (p : ProfileJet) (s : ℝ) :=
  unitCost B * Real.exp (-rate*s) * p false false 0 s + penal Real.sqrt (s/2)

structure SignInputs (B : Bulk ℝ) (p : ProfileJet) : Prop where
  initial : ∀ s : ℝ, 0 < s → s ≤ 0.02 → 0 ≤ p true false 1 s
  compact : ∀ (b : Bool) (s : ℝ), (if b then 1/50 else (131/100:ℝ)^2) ≤ s →
    s ≤ 29/2 → 0 ≤ p b false 0 s
  tail : ∀ (b : Bool) (s : ℝ), 29/2 ≤ s →
    -2*(if s < 23 then 0.00115 else 0.0000058) ≤ p b true 2 s
  short : ∀ s : ℝ, (855/1000:ℝ)^2 ≤ s → s ≤ (131/100:ℝ)^2 → 0 ≤ shortCurve B p s
  overlap : ∀ s : ℝ, (12091/10000:ℝ)^2 ≤ s → s ≤ (131/100:ℝ)^2 → 0 ≤ overlapGap B p s

end Interpolation

end PlanarLJ.Spectral
