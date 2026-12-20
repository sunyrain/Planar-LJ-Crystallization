import CapSlice
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

open Body Quant
variable {K : Set Pt} {x y s t : ℝ}

def spinAt (t : ℝ) : Pt := (Real.cos t,Real.sin t)
def moving (K : Set Pt) (t : ℝ) := rot (spinAt t) '' K
def rows (K : Set Pt) (t : ℝ) := width (moving K t ∩ sector)
def Y (K : Set Pt) (s t : ℝ) :=
  Quant.inverse (rows K t) (-(reach (moving K t)/2)) (reach (moving K t)/2)
    (s * ∫ y, rows K t y)
def X (K : Set Pt) (s t : ℝ) := right (moving K t) (Y K s t)

theorem spin_unit (t : ℝ) : unit (spinAt t) := by
  simp only [unit,norm2,dot,spinAt,← sq,Real.cos_sq_add_sin_sq]

theorem spin_add (s t : ℝ) (p : Pt) :
    rot (spinAt (s+t)) p = rot (spinAt s) (rot (spinAt t) p) := by
  ext <;> simp only [spinAt,rot,Real.cos_add,Real.sin_add] <;> ring

theorem moving_mem {p : Pt} (h : p ∈ moving K t) (s : ℝ) :
    rot (spinAt (s-t)) p ∈ moving K s := by
  obtain ⟨q,hq,rfl⟩ := h
  exact ⟨q,hq,by rw [← spin_add,sub_add_cancel]⟩

theorem moving_add (K : Set Pt) (s t : ℝ) : moving K (s+t) = moving (moving K t) s := by
  simp only [moving,Set.image_image]
  exact congrArg (fun f : Pt → Pt => f '' K) (funext (spin_add s t))

theorem moving_zero (K : Set Pt) : moving K 0 = K := by
  simp [moving,spinAt,rot]

theorem moving_area (K : Set Pt) (t : ℝ) :
    volume.real (moving K t) = volume.real K := rot_area (spin_unit t) K

namespace Hex

theorem moved (h : Hex K) (t : ℝ) : Hex (moving K t) := h.rotated (spin_unit t)

theorem rows_mass (h : Hex K) (t : ℝ) : (∫ y, rows K t y) = volume.real K / 6 := by
  rw [rows,(h.moved t).sector_mass,moving_area]

theorem rows_target (h : Hex K) (t : ℝ) : Target (rows K t)
    (-(reach (moving K t)/2)) (reach (moving K t)/2) := (h.moved t).sector_target

theorem rows_continuous (h : Hex K) (t : ℝ) : Continuous (rows K t) :=
  (h.moved t).width_continuous

theorem Y_bound (h : Hex K) (s t : ℝ) : |Y K s t| ≤ reach (moving K t)/2 :=
  abs_le.mpr ((h.rows_target t).chosen _).1

theorem point_mem (h : Hex K) (s t : ℝ) : (X K s t, Y K s t) ∈ moving K t ∩ sector :=
  (h.moved t).right_mem (h.Y_bound s t)

theorem Y_inside (h : Hex K) (hs : s ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    |Y K s t| < reach (moving K t)/2 := by
  have ht := h.rows_target t
  exact abs_lt.mpr (ht.inverse_inside
    ⟨mul_pos hs.1 ht.mass_pos,mul_lt_of_lt_one_left ht.mass_pos hs.2⟩)

theorem Y_order (h : Hex K) (hs : s ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    cum (rows K t) (Y K s t) = s * (volume.real K / 6) := by
  have ht := h.rows_target t
  rw [← h.rows_mass t]
  exact ht.cum_inverse ⟨mul_nonneg hs.1 ht.mass_pos.le,
    mul_le_of_le_one_left ht.mass_pos.le hs.2⟩

end Hex
end PlanarLJ.Cap.Slice
