import NumRoot
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

def squareB (a : BallR) := a.mul a
def twoB (a : BallR) := a.smul 2

theorem square_ok {a : BallR} {x : ℝ} (h : a.Holds x) : (squareB a).Holds (x^2) := by
  rw [sq]; exact h.mul h

theorem two_ok {a : BallR} {x : ℝ} (h : a.Holds x) : (twoB a).Holds (2*x) := by
  simpa only [Nat.cast_ofNat] using h.smul 2

def productB (l : List ℤ) (f : ℤ → BallC) :=
  prodR l (fun j => squareB (twoB (f j).im))

theorem product_ok {s : ℝ} {f : ℤ → BallC} (h : ∀ j, (f j).Holds (wave (φ j s)))
    (l : List ℤ) (hl : l.Nodup) :
    (productB l f).Holds (∏ j ∈ l.toFinset, (2*Real.sin (φ j s))^2) := by
  apply prodR_prod hl
  intro j _
  rw [← wave_sin]
  exact square_ok (two_ok (h j).im)

def fastB (a : ℤ) (e : Bool) (f : ℤ → BallC) :=
  let p := productB (indices.erase a) f
  if e then
    ((twoB κB).mul ((twoB (f a).im).mul (f a).re)).mul p
  else (squareB κB).smul 4 |>.mul p

theorem fastB_ok {s : ℝ} {f : ℤ → BallC} (h : ∀ j, (f j).Holds (wave (φ j s)))
    {a : ℤ} (ha : a ∈ residues) (e : Bool) :
    (fastB a e f).Holds (signal a e s) := by
  have hp := product_ok h _ (indices_ok.erase a)
  rw [indices_erase ha] at hp
  cases e
  · have he := ((square_ok kappa_ok).smul 4).mul hp
    simp only [Nat.cast_ofNat] at he
    exact he
  · have he := ((two_ok kappa_ok).mul ((two_ok (h a).im).mul (h a).re)).mul hp
    rw [wave_sin,wave_cos,← Real.sin_two_mul] at he
    exact he

def transformB (f : ℕ → BallR) (j : ℤ) :=
  (foldC (List.range 31) fun k => BallC.smul (f k) (rotorB j k)).divNat 31

theorem transform_ok {f : ℕ → BallR} {g : ℝ → ℝ} (h : ∀ k, (f k).Holds (g (point31 k)))
    (j : ℤ) : (transformB f j).Holds (read31 (fun s => ↑(g s)) j) := by
  have he := foldC_sum (l := List.range 31) List.nodup_range _ _
    (fun k _ => (rotor_ok j k).smul (h k))
  rw [List.toFinset_range] at he
  simpa only [Nat.cast_ofNat] using he.divNat (by decide : 0 < 31)

def fastModeB (a : ℤ) (e : Bool) := transformB (fun k => fastB a e (circleB k))
def slowModeB := transformB (fun k => productB indices (circleB k))

theorem fastMode_ok {a : ℤ} (ha : a ∈ residues) (e : Bool) (j : ℤ) :
    (fastModeB a e j).Holds (fourier a e j) :=
  transform_ok (g := signal a e) (fun k => fastB_ok (circle_ok k) ha e) j

theorem slowMode_ok {j : ℤ} (hj : j ∈ modes) :
    (slowModeB j).Holds (coeff j) := by
  rw [coeff_explicit hj]
  apply transform_ok
  intro k
  have h := product_ok (circle_ok k) _ indices_ok
  rw [indices_set] at h
  exact h

def nodeB (n j : ℤ) := phaseB 36 (n-j)

theorem nodeB_ok (n j : ℤ) : (nodeB n j).Holds (wave (φ j n)) := by
  simpa only [φ,Nat.cast_ofNat,Int.cast_sub] using phase_ok (by decide : 0 < 36) (n-j)

def qB (n : ℤ) := fastB (n%36) false (nodeB n)

def deltaB (n : ℤ) := foldR (indices.erase (n%36)) fun j =>
  ((twoB κB).mul (nodeB n j).re).div (nodeB n j).im

theorem qB_ok {n : ℤ} (hn : Mark n) : (qB n).Holds (Q n) :=
  fastB_ok (nodeB_ok n) hn false

theorem deltaB_ok {n : ℤ} (hn : Mark n)
    (ha : ∀ j ∈ residues.erase (n%36), (nodeB n j).im.apart = true) :
    (deltaB n).Holds (Δ n) := by
  have ht := indices_erase hn
  unfold Δ
  rw [← ht]
  apply foldR_sum (indices_ok.erase _)
  rw [ht]
  intro j hj
  rw [logTerm,← wave_cos,← wave_sin]
  exact ((two_ok kappa_ok).mul (nodeB_ok n j).re).div (nodeB_ok n j).im (ha _ hj)

end Interpolation

end PlanarLJ.Spectral
