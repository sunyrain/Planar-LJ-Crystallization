import NumLaplace
import NumInverse
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Hints

open Laplace

def cFixed := BallR.frac 15364 100000
def pFixed := BallR.frac 14365 10000000
def signP (b : Bool) := if b then pFixed else pFixed.neg
def jumpB (b : Bool) (n : ℤ) :=
  if b then BallR.constant 0 else if n = 1 then shiftB else BallR.constant 0

theorem cFixed_ok : cFixed.Holds freeC := by
  norm_num [freeC,cFixed,BallR.frac,BallR.Holds,BallR.scale]

theorem pFixed_ok : pFixed.Holds slowP := by
  norm_num [slowP,pFixed,BallR.frac,BallR.Holds,BallR.scale]

theorem signP_ok (b : Bool) : (signP b).Holds (slow b) := by
  cases b
  · exact pFixed_ok.neg
  exact pFixed_ok

variable {B : Bulk ℝ}

theorem jump_ok (hb : B.correct) (b : Bool) (n : ℤ) :
    (jumpB b n).Holds (jump B b n) := by
  simp only [jumpB,jump]
  split_ifs <;> first | exact BallR.zero | exact shift_ok hb

def targetB (b : Bool) (n : ℤ) (d : Bool) :=
  let z := BallR.exactInt n
  let f := (πB.mul τB).mul z
  let w₀ := weightB b 0 τB z 24
  let w₁ := weightB b 1 τB z 24
  let y := (f.exp.mul (jumpB b n)).add w₀.2
  let r := if d then w₁.2.add (((πB.mul τB).sub (deltaB n)).mul y) else y
  (f.safe && w₀.1 && w₁.1,r.div (qB n))

def targetOK (b : Bool) (i : Slot) := (targetB b (early i.1) i.2).1

def rhsB (b : Bool) (i : Slot) :=
  (((targetB b (early i.1) i.2).2).sub (cFixed.mul (entry i 0))).sub
    ((signP (!b)).mul (entry i 22))

theorem target_ok (hb : B.correct) (b : Bool) (i : Slot) (he : targetOK b i = true) :
    (targetB b (early i.1) i.2).2.Holds (target B b (early i.1) 0.54 i.2) := by
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨hf,h₀⟩ := Bool.and_eq_true_iff.mp h₀
  obtain ⟨hq,hd⟩ := node_safe (early_mark i.1) (Bool.and_eq_true_iff.mp (row_safe i)).1
  have hz := BallR.int (early i.1)
  have hw := pi_ok.mul tau_ok
  have hy := (((hw.mul hz).checked hf).mul (jump_ok hb b (early i.1))).add
    (weighted_ok hb (early_pos _) hz tau_ok b 0 h₀)
  have hk := weighted_ok hb (early_pos _) hz tau_ok b 1 h₁
  rw [target_eq hb b (early_pos _)]
  apply BallR.Holds.div _ (qB_ok (early_mark _)) hq
  dsimp only
  split
  · exact hk.add ((hw.sub hd).mul hy)
  exact hy

theorem rhs_ok (hb : B.correct) (b : Bool) (i : Slot) (he : targetOK b i = true) :
    (rhsB b i).Holds ((matrix B).r b i) :=
  ((target_ok hb b i he).sub (cFixed_ok.mul (fixed_entry hb i))).sub
    ((signP_ok _).mul (principal_entry hb i))

end Hints

end Interpolation

end PlanarLJ.Spectral
