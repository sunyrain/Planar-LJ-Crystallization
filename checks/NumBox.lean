import NumBall
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace LatticeBox

open PlanarLJ.Analysis

def upto (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => upto f k + f (k+1)

theorem split_axis (f : ℤ → ℕ) (k : ℕ) :
    ((axisZ k).map f).sum = f 0 + upto (fun n => f n + f (-n)) k := by
  induction k with
  | zero => simp [axisZ,upto]
  | succ k ih =>
    simp only [axisZ,List.map_cons,List.sum_cons,ih,upto]
    omega

def edge (f : ℕ → ℕ) (i : ℕ) := f (i*i) + f (i*i)
def pairSum (f : ℕ → ℕ) (i j : ℕ) :=
  f (i*i+j*j+i*j) + f (i*i+j*j-i*j)
def quarter (f : ℕ → ℕ) (k : ℕ) (i : ℕ) :=
  f (i*i) + upto (pairSum f i) k

def box (f : ℕ → ℕ) (k : ℕ) :=
  f 0 + upto (edge f) k + upto (fun i => quarter f k i + quarter f k i) k

theorem pair_nat (f : ℕ → ℕ) (i j : ℕ) :
    f (Analysis.form i j) + f (Analysis.form i (-j)) = pairSum f i j := by
  rw [Analysis.form,Analysis.form,pairSum]
  have hp : (i:ℤ)*i+j*j-i*j ≥ 0 := by nlinarith [sq_nonneg ((i:ℤ)-j)]
  congr 2
  · rw [show (i:ℤ)*i+i*j+j*j = ↑(i*i+j*j+i*j) by push_cast; ring,Int.toNat_natCast]
  · rw [show (i:ℤ)*i+i*(-↑j)+(-↑j)*(-↑j) = (i:ℤ)*i+j*j-i*j by ring]
    apply (Nat.cast_injective (R := ℤ))
    rw [Int.toNat_of_nonneg hp,Int.natCast_sub (by exact_mod_cast (show (i:ℤ)*j ≤ i*i+j*j by linarith))]
    push_cast
    ring

theorem box_eq (f : ℕ → ℕ) (k : ℕ) : tot k f = box f k := by
  have simple (i : ℕ) : ((i:ℤ)*i).toNat = i*i := by rw [← Int.natCast_mul,Int.toNat_natCast]
  let row (i : ℤ) := ((axisZ k).map fun j => f (Analysis.form i j)).sum
  have hp (i : ℕ) : row i = quarter f k i := by
    unfold row
    rw [split_axis,quarter]
    simp only [pair_nat]
    simp [Analysis.form,simple]
  have hm (i : ℕ) : row (-↑i) = row i := by
    unfold row
    rw [split_axis,split_axis]
    simp only [Analysis.form,neg_mul,mul_neg,neg_neg,mul_zero,add_zero]
    congr 2
    funext j
    rw [add_comm]
  have h0 : row 0 = f 0 + upto (edge f) k := by
    unfold row
    rw [split_axis]
    unfold edge
    simp [Analysis.form,simple]
  change ((axisZ k).map row).sum = _
  rw [split_axis,h0,box]
  simp only [hm,hp]

end LatticeBox

end Interpolation

end PlanarLJ.Spectral
