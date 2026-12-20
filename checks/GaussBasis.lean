import GaussFast
import GaussCoeffs
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

open Coefficients

/-- Canceled trigonometric columns. Coefficients outside the desired
finite support may be set to zero. -/
def fastPart (x y : ℤ → ℝ) (s : ℝ) :=
  ∑ a ∈ residues, (x a * fastC a s + y a * fastL a s)

theorem fast_part_spectrum (x y : ℤ → ℝ) :
    ∃ b : ℤ → ℂ, ∀ s, polynomial b s = (fastPart x y s : ℂ) := by
  classical
  have hf (a : ℤ) (ha : a ∈ residues) : ∃ d : ℤ → ℂ, ∀ s,
      polynomial d s = ↑(x a * fastC a s + y a * fastL a s) := by
    obtain ⟨C,hC⟩ := (fast_spectra ha).1.collect
    obtain ⟨L,hL⟩ := (fast_spectra ha).2.collect
    refine ⟨fun j => x a * C j + y a * L j,?_⟩
    intro s
    rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,hC,hL,polynomial,
      Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  choose! d hd using hf
  refine ⟨fun j => ∑ a ∈ residues, d a j,?_⟩
  intro s
  rw [fastPart,Complex.ofReal_sum]
  unfold polynomial
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a ha => hd a ha s

/-- One side of the interpolant, in units including 12d₀. -/
structure Basis where
  x : ℤ → ℝ
  y : ℤ → ℝ
  p : ℝ
  n : ℕ → ℝ
  node : ∀ i, Node (n i)
  l : ℕ → ℝ
  c : ℕ → ℝ
  hl : Summable (fun i => |l i|)
  hc : Summable (fun i => |c i|)

namespace Basis
variable (W : Basis)

def data : Coefficients where
  fast := (fast_part_spectrum W.x W.y).choose
  slow := fun j => W.p * coeff j
  n := W.n
  l := fun i => W.l i
  c := fun i => W.c i
  hl := by simpa only [Complex.norm_real,Real.norm_eq_abs] using W.hl
  hc := by simpa only [Complex.norm_real,Real.norm_eq_abs] using W.hc

def band := W.data.frequencies

theorem wave_sum {s : ℝ} (hs : 0 ≤ s) :
    W.band.U s = (atom ↑(0.54:ℝ) s * ↑(fastPart W.x W.y s) +
      atom ↑(0.34:ℝ) s * (W.p * (principal s:ℂ) +
        ∑' i, (W.l i * rationalL (W.n i) s + W.c i * rationalC (W.n i) s))).re := by
  have hf : polynomial W.data.fast s = ↑(fastPart W.x W.y s) :=
    (fast_part_spectrum W.x W.y).choose_spec s
  have hp : polynomial W.data.slow s = W.p * (principal s:ℂ) := by
    rw [polynomial,principal_spectrum.choose_spec,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_assoc _ _ _
  rw [band,W.data.represented hs,hf,hp]
  rfl

theorem off_node (i : ℕ) {s : ℝ} (hs : s ≠ W.n i) :
    W.data.remainder s i =
      W.l i * (↑(principal s) / ↑(s-W.n i)) +
      W.c i * (↑(principal s) / (↑(s-W.n i):ℂ)^2) := by
  obtain ⟨hl,hc⟩ := principal_quotients (W.node i) hs
  rw [← hl,← hc]
  rfl

end Basis

end PlanarLJ.Spectral
