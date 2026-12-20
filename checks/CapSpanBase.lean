import CapSpeed
import CapQuantMove
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Span

open Quant
local notation "k" => Real.sqrt 3
variable {M x y u v r s t : ℝ} {f g : ℝ → ℝ} {a b c d : ℝ}

def shift (M : ℝ) := 19/250*M
def tip (f : ℝ → ℝ) (y : ℝ) := k*|y| + f y

/-- The bounds hold outside the projection as well, with width zero
and the vertex extended along the sides of the sector. -/
structure Strip (M : ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop extends Target f a b where
  pos : 0 < M
  start : a ≤ 0
  stop : 0 ≤ b
  width : ∀ y, 0 ≤ f y
  inner : ∀ y, 3/4*M^2 ≤ tip f y ^ 2 + y^2
  outer : ∀ y ∈ Set.Icc a b, tip f y ^ 2 + y^2 ≤ M^2
  zero : ∀ y, y ∉ Set.Icc a b → f y = 0

theorem k_sq : k^2 = 3 := Real.sq_sqrt (by norm_num)
theorem k_gt : 173/100 < k := by nlinarith only [k_sq,Real.sqrt_nonneg 3]
theorem k_lt : k < 7/4 := by nlinarith only [k_sq]
theorem shift_pos (hm : 0 < M) : 0 < shift M := by unfold shift; positivity

theorem Strip.slice (hf : Strip M f a b) (y : ℝ) : k*|y| ≤ tip f y :=
  le_add_of_nonneg_right (hf.width _)

theorem Strip.xpos (hf : Strip M f a b) (y : ℝ) : 0 ≤ tip f y :=
  le_trans (by positivity) (hf.slice y)

theorem Strip.xmin (hf : Strip M f a b) (y : ℝ) : 3/4*M ≤ tip f y := by
  have h := pow_le_pow_left₀ (by positivity) (hf.slice y) 2
  rw [mul_pow,k_sq,sq_abs] at h
  nlinarith only [h,hf.inner y,hf.xpos y,hf.pos]

theorem Strip.fmax (hf : Strip M f a b) (y : ℝ) : f y ≤ M := by
  by_cases hy : y ∈ Set.Icc a b
  · have ht : tip f y ≤ M := by nlinarith only [hf.outer y hy,hf.pos,sq_nonneg y]
    exact (le_add_of_nonneg_left (show 0 ≤ k*|y| by positivity)).trans ht
  rw [hf.zero y hy]
  exact hf.pos.le

theorem Strip.fmin (hf : Strip M f a b) (hy : |y| ≤ shift M) : 3/5*M ≤ f y := by
  have ht := hf.xmin y
  unfold tip at ht
  have hh := mul_le_mul k_lt.le hy (abs_nonneg _) (by norm_num)
  unfold shift at hh
  linarith only [ht,hh,hf.pos]

theorem Strip.diagonal (hf : Strip M f a b) (y : ℝ) : 3/2*M ≤ k*tip f y+|y| := by
  have he : 3*(tip f y^2+y^2) ≤ (k*tip f y+|y|)^2 := by
    have h : |y| ≤ k * tip f y := by
      have hh := mul_le_mul_of_nonneg_left (hf.slice y) (Real.sqrt_nonneg 3)
      rw [← mul_assoc,← sq,k_sq] at hh
      linarith only [hh,abs_nonneg y]
    have ht := mul_le_mul_of_nonneg_left h (abs_nonneg y)
    linear_combination 2 * ht - (tip f y)^2 * k_sq - 3 * sq_abs y
  have hh := mul_nonneg (Real.sqrt_nonneg 3) (hf.xpos y)
  nlinarith only [he,hf.inner y,hh,abs_nonneg y,hf.pos]

theorem Strip.compare (hf : Strip M f a b) (hg : Strip M g c d)
    (hy : |y| + shift M ≤ |x|) : g x ≤ f y := by
  by_cases hx : x ∈ Set.Icc c d
  swap
  · rw [hg.zero x hx]
    exact hf.width _
  by_contra! h
  have hp := shift_pos hf.pos
  have hm : tip f y + k*shift M ≤ tip g x := by
    unfold tip
    linarith only [mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg 3),h]
  have hh := pow_le_pow_left₀ (add_nonneg (hf.xpos y) (by positivity)) hm 2
  have hu := pow_le_pow_left₀ (by positivity) hy 2
  have hd := mul_le_mul_of_nonneg_left (hf.diagonal y) hp.le
  have he : M^2 < 3/4*M^2 + 2*shift M*(3/2*M) + 4*shift M^2 := by
    unfold shift
    nlinarith only [sq_pos_of_pos hf.pos]
  rw [add_sq,mul_pow,k_sq] at hh
  rw [add_sq,sq_abs,sq_abs] at hu
  linarith only [hf.inner y,hg.outer x hx,hh,hu,hd,he]

end Span

end PlanarLJ.Cap
