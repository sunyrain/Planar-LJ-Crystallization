import NumPoints
import InterpSlice
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

open Hints

def spectrum (j : ℤ) := BallR.grid (waveNorm 22 j)
def priceAt (t : Bool) (i : ℕ) := BallR.grid (bandMax t i)
def lineCost (e : Bool) (cost : ℕ → ℝ) :=
  ∑ j : Mode, spectrum j * variation e j.val.natAbs cost

theorem spectrum_ok {j : ℤ} (hj : j ∈ modes) : ‖coeff j‖ ≤ spectrum j :=
  BallR.norm_upper (wave_principal hj)

def bandMassB (e : Bool) (n i : ℕ) :=
  let u := πB.divNat 18
  if e then u else (squareB u).mul
    (((BallR.constant n).sub (BallR.constant i)).sub (BallR.frac 1 2))

def variationB (e : Bool) (n : ℕ) (f : ℕ → BallR) :=
  foldR (List.range n) fun i => (bandMassB e n i).mul (f i)

def lineCostB (e : Bool) (f : ℕ → BallR) :=
  foldR freqs fun j => (BallR.exactGrid (waveNorm 22 j)).mul (variationB e j.natAbs f)

theorem bandMass_ok (e : Bool) (n i : ℕ) : (bandMassB e n i).Holds (bandMass e n i) := by
  have hp : (πB.divNat 18).Holds (Real.pi/18) := by
    simpa only [Nat.cast_ofNat] using pi_ok.divNat (by decide : 0 < 18)
  cases e
  · have hh : (BallR.frac 1 2).Holds (1/2) := by
      simpa only [Nat.cast_one,Nat.cast_ofNat] using BallR.ratio 1 (by decide : 0 < 2)
    exact (square_ok hp).mul (((BallR.nat n).sub (BallR.nat i)).sub hh)
  exact hp

theorem lineCost_ok (e : Bool) {f : ℕ → BallR} {cost : ℕ → ℝ}
    (h : ∀ i, (f i).Holds (cost i)) : (lineCostB e f).Holds (lineCost e cost) := by
  apply sum_modes_real _ (fun j => spectrum j * variation e j.natAbs cost)
  intro j _
  apply (BallR.grid_ok _).mul
  unfold variation
  rw [← List.toFinset_range]
  exact foldR_sum List.nodup_range _ _ fun i _ => (bandMass_ok e _ i).mul (h i)

def lineCap (t : Bool) : ℝ := if t then tailCap else 376
def lineCapB (t : Bool) := if t then BallR.frac 25 (10^9) else BallR.constant 376

theorem lineCap_ok (t : Bool) : (lineCapB t).Holds (lineCap t) := by
  cases t
  · simpa only [Nat.cast_ofNat] using BallR.nat 376
  norm_num [lineCap,lineCapB,tailCap,BallR.Holds,BallR.frac,BallR.scale]

set_option maxRecDepth 30000
set_option maxHeartbeats 60000000

theorem variation_le (e : Bool) : lineCost e (fun _ => 1) ≤ 123 := by
  have hu : (BallR.constant 123).Holds 123 := by simpa only [Nat.cast_ofNat] using BallR.nat 123
  exact (lineCost_ok e (fun _ => BallR.one)).le hu (by cases e <;> decide +kernel)

theorem line_limit (t e : Bool) : lineCost e (priceAt t) ≤ lineCap t :=
  (lineCost_ok e (fun i => BallR.grid_ok (bandMax t i))).le (lineCap_ok t)
    (by cases t <;> cases e <;> decide +kernel)

variable {B : Bulk ℝ}

theorem finite_covered (hb : B.correct) : finiteRows.covers B.b (priceAt false) := by
  intro i hi t ht
  obtain ⟨he,hu⟩ := band_price false hi
  exact (price_finite hb (by norm_num) (by norm_num) sigma_ok
    (freq_ok i) (freq_ok (i+1 : ℕ)) ht he).mono hu

theorem tail_covered (hb : B.correct) : tailRows.covers B.b (priceAt true) := by
  intro i hi t ht
  obtain ⟨he,hu⟩ := band_price true hi
  exact (price_tail hb (by norm_num) (by norm_num) sigma_ok
    (freq_ok i) (freq_ok (i+1 : ℕ)) ht he).mono hu

theorem finite_bound (hb : B.correct) : ColBound (matrix B).B 376 := by
  intro j
  by_cases hj : Active j.1
  · have h := (Rows.line_budget hb.1 (finite_covered hb) (fun _ h => spectrum_ok h)
      (late j.1) j.2).mono (line_limit false j.2)
    simp only [matrix,rationalCol,if_pos hj]
    exact h
  simp only [matrix,rationalCol,if_neg hj]
  exact Budget.zero (by norm_num)

theorem tail_bound (hb : B.correct) : ColBound (matrix B).D tailCap := by
  intro j
  by_cases hj : Active j.1
  · have h := (Rows.line_budget hb.1 (tail_covered hb) (fun _ h => spectrum_ok h)
      (late j.1) j.2).mono (line_limit true j.2)
    simp only [matrix,rationalCol,if_pos hj]
    exact h
  simp only [matrix,rationalCol,if_neg hj,restrictRow,ite_self]
  exact Budget.zero (by norm_num [tailCap])

end Interpolation

end PlanarLJ.Spectral
