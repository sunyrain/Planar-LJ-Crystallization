import Mathlib.Geometry.Euclidean.Triangle
import LocalEnergy
import CapEarsDraw
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Real

def ratio (a b c : Pt) := EuclideanGeometry.angle (asComplex c) (asComplex a) (asComplex b) / π

theorem ratio_bounds (a b c : Pt) : ratio a b c ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (EuclideanGeometry.angle_nonneg _ _ _) pi_pos.le,
    (div_le_one pi_pos).mpr (EuclideanGeometry.angle_le_pi _ _ _)⟩

theorem dist_complex (a b : Pt) : dist (asComplex a) (asComplex b) = len a b := by
  rw [dist_comm,dist_eq_norm,len_complex]

theorem len_triangle (a b c : Pt) : len a c ≤ len a b + len b c := by
  simp only [← dist_complex]
  exact dist_triangle _ _ _

theorem ratio_angle (a b c : Pt) :
    Angle (len c a) (len a b) (len b c) (ratio a b c) := by
  refine ⟨ratio_bounds a b c,?_⟩
  have he := EuclideanGeometry.law_cos (asComplex c) (asComplex a) (asComplex b)
  rw [ratio,mul_div_cancel₀ _ pi_pos.ne']
  simp only [dist_complex,len_symm c b,len_symm b a] at he
  simpa only [sq] using he

variable {a b c : Pt}

private theorem asComplex_ne (h : a ≠ b) : asComplex a ≠ asComplex b :=
  fun e => h (Prod.ext (congrArg Complex.re e) (congrArg Complex.im e))

theorem ratio_sum (h : leftOf a b c) : ratio a b c + ratio b c a + ratio c a b = 1 := by
  rw [ratio,ratio,ratio,← add_div,← add_div]
  have hn := asComplex_ne (leftNeq (leftCyc (leftCyc h))).symm
  rw [EuclideanGeometry.angle_add_angle_add_angle_eq_pi (asComplex b) hn,div_self pi_pos.ne']

theorem ratio_third (h : leftOf a b c) (hab : len a b ≤ len b c)
    (hac : len a b ≤ len c a) : ratio c a b ≤ 1/3 := by
  have hp : 0 < len b c := Real.sqrt_pos.mpr (squarePos b c (leftNeq (leftCyc h)))
  have hq : 0 < len c a := Real.sqrt_pos.mpr (squarePos c a (leftNeq (leftCyc (leftCyc h))))
  have hc := PlanarLJ.LocalEnergy.smallest_angle hp hq
    (show 0 ≤ len a b from sqrt_nonneg _) hab hac
    (c := cos (π*ratio c a b)) (by
      linarith only [(ratio_angle c a b).2])
  by_contra! ht
  have h₁ : π/3 < π * ratio c a b := by linarith only [mul_lt_mul_of_pos_left ht pi_pos]
  have h₂ : π * ratio c a b ≤ π := mul_le_of_le_one_right pi_pos.le (ratio_bounds c a b).2
  have hs := strictAntiOn_cos ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
    ⟨by linarith [pi_pos],h₂⟩ h₁
  rw [cos_pi_div_three] at hs
  exact hs.not_ge hc

def whole (a b c : Pt) := Piece.face a b c (ratio a b c) (ratio b c a) (ratio c a b)
def joined (a b c : Pt) := Piece.side a b (ratio a b c) (ratio b c a)
def alone (a b c : Pt) := Piece.lone a (ratio a b c)
def outer (a b c : Pt) := Piece.hull a b c (2-ratio a b c)

theorem shape_whole (h : leftOf a b c)
    (hab : len a b ≤ 42/10) (hca : len c a ≤ 42/10) : (whole a b c).Shape :=
  ⟨sqrt_pos.mpr (squarePos a b (leftNeq h)),sqrt_pos.mpr (squarePos b c (leftNeq (leftCyc h))),
    sqrt_pos.mpr (squarePos c a (leftNeq (leftCyc (leftCyc h)))),hab,hca,ratio_sum h,
    ratio_angle b c a,ratio_angle c a b⟩

theorem shape_joined (h : leftOf a b c) (hab : len a b ≤ 21/10)
    (hbc : 21/10 ≤ len b c) (hca : 21/10 ≤ len c a) : (joined a b c).Shape := by
  refine ⟨hab,ratio_bounds a b c,ratio_bounds b c a,?_⟩
  linarith only [ratio_sum h,ratio_third h (hab.trans hbc) (hab.trans hca)]

theorem shape_alone (a b c : Pt) : (alone a b c).Shape := (ratio_bounds a b c).1
theorem shape_outer (a b c : Pt) : (outer a b c).Shape := by
  change 1 ≤ 2-ratio a b c
  linarith only [(ratio_bounds a b c).2]

end PlanarLJ.Cap.Push
