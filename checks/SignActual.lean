import SignWave
import SignLapStart
import SignProof
import SignProofFar
import SignProofOverlap
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {B : Bulk ℝ}

/-- Both sides of the exact interpolant use the same two differentiated
terms. Only strict positivity of the squared radius is required. -/
def proofJet (hb : B.correct) (b cut : Bool) (j : ℕ) (s : ℝ) :=
  lapJet B b j s + toneJet hb b cut j s

theorem actual_tracks (hb : B.correct) : Tracks B (proofJet hb) := by
  intro b cut j s hj hs
  rw [proofJet,add_sub_add_left_eq_sub]
  exact tone_error hb b cut hj hs

/-- Row zero is unshifted on both sides, so its signed residual gives
the normalized gap at every positive argument. -/
theorem proof_value (hb : B.correct) (b cut : Bool) (s : ℝ) (hs : 0 < s) :
    proofJet hb b cut 0 s = gapNorm B (exactKernel hb) b cut s := by
  have he : (if b then weightedDual ((exactKernel hb).V B) s
      else direct B ((exactKernel hb).H B) rate 0 s) =
      contactFun B (actual B (fastSolution hb) (tailSolution hb)) b 0 s := by
    cases b <;> rfl
  rw [proofJet,lapJet_zero hb b hs,toneJet_zero hb b cut hs,gapNorm,he,signed_residual]
  simp only [mainLap,tone,residual,Laplace.raw_eq hb hs,Laplace.jump,
    if_neg (zero_ne_one : (0:ℤ) ≠ 1),ite_self,zero_add]
  have hu := (unit_pos hb).ne'
  field_simp
  ring

theorem actual_law (hb : B.correct) : SignLaw B (exactKernel hb) (proofJet hb) where
  bulk := hb
  contacts := exact_contacts hb
  value := proof_value hb
  step b cut j _ hs := (lapJet_diff hb b j hs).fun_add (toneJet_diff hb b cut j hs)

theorem assemble_signs {K : Kernel} {p : ProfileJet} (h : SignLaw B K p) (hp : Tracks B p)
    (hcompact : ∀ (b : Bool) (s : ℝ), (if b then 1/50 else (131/100:ℝ)^2) ≤ s →
      s ≤ 29/2 → 0 ≤ p b false 0 s)
    (hshort : ∀ s : ℝ, (855/1000:ℝ)^2 ≤ s → s ≤ (131/100:ℝ)^2 → 0 ≤ shortCurve B p s) :
    SignInputs B p where
  initial := start_check h.bulk hp
  compact := hcompact
  tail := far_check h.bulk hp
  short := hshort
  overlap := overlap_check h hp hshort

end Interpolation

end PlanarLJ.Spectral
