import NumData
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Hints

def place (i : Slot) := 2*i.1.val + i.2.toNat
def idx (j : Slot) := place j + 2

def scaled (n : ℤ) (r : ℕ) : BallR := ⟨n*10^34,r⟩
def amount (n : ℤ) : ℝ := n/10^16

theorem exact_hint (n : ℤ) : (scaled n 0).Holds (amount n) := by
  simp only [scaled,amount,BallR.Holds,BallR.scale,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero]
  rw [show (n:ℝ)/10^16*10^50-n*10^34 = 0 by ring,abs_zero]

def mode (c : ℕ) (j : ℤ) : BallC :=
  let p := ((waves.getD c []).getD (j+15).toNat (0,0))
  ⟨scaled p.1 (6*10^35),scaled p.2 (6*10^35)⟩

def entry (i : Slot) (c : ℕ) : BallR :=
  scaled ((entries.getD (place i) []).getD c 0) (10^39)

def pre (plusSign : Bool) (i j : Slot) :=
  (((if plusSign then plus else minus).getD (place i) []).getD (place j) 0)

def seed (b : Bool) (i : Slot) := (trial.getD b.toNat []).getD (place i) 0

def rawMode (c : ℕ) (j : ℤ) :=
  if c = 22 then slowModeB j else fastModeB (indices.getD (c/2) 0) (decide (c%2 = 1)) j

def modeCheck (c : ℕ) := freqs.all fun j => (rawMode c j).inside (mode c j)

theorem check_mode (c : ℕ) (h : modeCheck c = true) {j : ℤ} (hj : j ∈ modes) :
    (rawMode c j).inside (mode c j) = true :=
  List.all_eq_true.mp h _ (by rwa [← List.mem_toFinset,freqs_set])

theorem label : ∀ i : Slot, idx i < 22 ∧ indices.getD (idx i/2) 0 = early i.1 ∧
    decide (idx i%2 = 1) = i.2 := by
  simp only [Prod.forall]
  decide +kernel

def rowAt (i : Slot) (c : ℕ) (k : BallR) : BallR :=
  (foldC freqs fun j => (mode c j).mul
    (dualB (early i.1) τB i.2 k (freqB j))).re

def row (i : Slot) (c : ℕ) := if c = 22 then rowAt i c σB else rowAt i c τB

def rowCheck (i : Slot) :=
  columnOK i && (List.range 23).all fun c => (row i c).inside (entry i c)

end Hints

end Interpolation

end PlanarLJ.Spectral
