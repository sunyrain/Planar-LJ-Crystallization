import InterpBasis
import InterpSample
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

def signal (a : ℤ) (e : Bool) (s : ℝ) := if e then fastL a s else fastC a s
def fourier (a : ℤ) (e : Bool) := read31 (fun s => ↑(signal a e s))

theorem isolated {a : ℤ} (ha : a ∈ residues) (e : Bool) (s : ℝ) :
    ∑ r ∈ residues, (spike a e r false * fastC r s + spike a e r true * fastL r s) =
      signal a e s := by
  cases e <;> simp [signal,spike,ha]

theorem finite_eval (x : Seq₁ Slot) (s : ℝ) :
    fastPart (fun r => coor x r false) (fun r => coor x r true) s =
      finiteAct x (fun a e => signal a e s) := by
  rw [finiteAct,← isolated (by decide : (0:ℤ) ∈ residues) false]
  have hj (j : Slot) := isolated (early_data j.1).2.2 j.2 s
  simp_rw [← hj,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [coor,add_mul,Finset.sum_mul,mul_add]
  rw [add_add_add_comm]
  congr 1
  · ring
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

variable (u : ℝ) (b : Bool) (x : Seq₁ Slot) (w : Seq₁ Tail)

theorem family_eval (s : ℝ) :
    fastPart (family u b x w).x (family u b x w).y s =
      u * finiteAct x (fun a e => signal a e s) := by
  rw [← finite_eval,fastPart,fastPart,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [family]
  ring

def modeMix (x : Seq₁ Slot) (j : ℤ) :=
  ↑freeC * fourier 0 false j +
    ∑ k : Slot, ↑(x k) * fourier (early k.1) k.2 j

theorem family_modes {j : ℤ} (hj : j ∈ modes) :
    (family u b x w).data.fast j = u * modeMix x j := by
  rw [fast_explicit _ hj]
  simp only [family_eval,finiteAct,modeMix,fourier,read31,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_sum,← mul_div_assoc,← Finset.sum_div,← add_div]
  congr 1
  simp only [add_mul,mul_add,Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib,mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ)]

/-- A point contribution, after applying the row weight and the value
or slope functional. -/
def pointAct (n : ℤ) (v : ℝ) (d : Bool) (β k : ℝ) (f : ℤ → ℂ) :=
  (∑ j : Mode, f j * dualAt n v d β k (gridFreq j)).re

def fastCol (n : ℤ) (v : ℝ) (d : Bool) (β : ℝ) (a : ℤ) (e : Bool) :=
  pointAct n v d β 0.54 (fourier a e)

def slowCol (n : ℤ) (v : ℝ) (d : Bool) (β : ℝ) :=
  pointAct n v d β 0.34 coeff

theorem fast_mix (n : ℤ) (v : ℝ) (d : Bool) (β : ℝ) :
    pointAct n v d β 0.54 (modeMix x) = finiteAct x (fastCol n v d β) := by
  simp only [pointAct,modeMix,finiteAct,fastCol,add_mul,Finset.sum_mul,Finset.sum_add_distrib,
    Complex.re_sum,Complex.add_re,mul_assoc,Complex.re_ofReal_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Slot))]

end Interpolation

end PlanarLJ.Spectral
