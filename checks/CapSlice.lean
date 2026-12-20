import CapSliceFiber
import CapQuantMove
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

open Body
variable {K : Set Pt} {x y u v w k : ℝ}

namespace Hex

private theorem chord (h : Hex K) (hx : (x,y) ∈ K) (hv : (v,w) ∈ K)
    (hu : u ∈ _root_.segment ℝ y w) (hk : x-v ≤ k*(w-y)) :
    x ≤ right K u + k*(u-y) := by
  obtain ⟨a,b,ha,hb,he,rfl⟩ := hu
  have hh := h.le_right (x := a*x+b*v) (y := a*y+b*w) (h.convex hx hv ha hb he)
  simp only [smul_eq_mul]
  linarith only [hh,mul_le_mul_of_nonneg_left hk hb,congrArg (fun t => t*(x+k*y)) he]

/-- A violation of the cone bound would put the vertex above both
sector walls. Its two neighbours in the rotation orbit bracket the
comparison height, so the corresponding chord contradicts maximality. -/
private theorem cone (h : Hex K) (y u : ℝ) :
    right K y ≤ right K u + Real.sqrt 3 * |u-y| := by
  by_contra! hbad
  let x := right K y
  have h₀ : Real.sqrt 3 * (|u| + |u-y|) < x := by
    rw [mul_add]
    exact lt_of_le_of_lt (add_le_add (base_le K u) le_rfl) hbad
  have h₁ : Real.sqrt 3 * |y| < x := by
    have h₂ : |y| ≤ |u| + |u-y| := by simpa using abs_sub u (u-y)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg _)) h₀
  have ht : |y| ≤ reach K/2 := by
    by_contra! hh
    exact h₁.ne (h.right_exterior hh.le).symm
  have hz : (x,y) ∈ K := (h.right_mem ht).1
  have h₂ := mul_lt_mul_of_pos_left h₀ (Real.sqrt_pos.mpr (show (0:ℝ) < 3 by norm_num))
  rw [← mul_assoc,Real.mul_self_sqrt (by norm_num)] at h₂
  have h₃ := congrArg (fun t : ℝ => t*x) (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))
  apply hbad.not_ge
  rcases le_total y u with hy|hy
  · rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    have hw : u ≤ Real.sqrt 3/2*x+y/2 := by
      linarith only [h₂,le_abs_self u,le_abs_self (u-y),abs_nonneg u,abs_nonneg (u-y)]
    apply h.chord hz (v := x/2-Real.sqrt 3/2*y) (w := Real.sqrt 3/2*x+y/2)
      (h.advance_mem hz)
    · rw [segment_eq_Icc (hy.trans hw)]
      exact ⟨hy,hw⟩
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_left (le_abs_self y) (Real.sqrt_nonneg 3)]
  rw [abs_of_nonpos (sub_nonpos.mpr hy),← neg_mul_neg (Real.sqrt 3),neg_neg]
  have hw : y/2-Real.sqrt 3/2*x ≤ u := by
    linarith only [h₂,neg_le_abs u,neg_le_abs (u-y),abs_nonneg u,abs_nonneg (u-y)]
  apply h.chord hz (v := x/2+Real.sqrt 3/2*y) (w := y/2-Real.sqrt 3/2*x)
    (h.retreat_mem hz)
  · rw [segment_symm,segment_eq_Icc (hw.trans hy)]
    exact ⟨hw,hy⟩
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left (neg_le_abs y) (Real.sqrt_nonneg 3)]

theorem right_lip (h : Hex K) (y u : ℝ) :
    |right K y - right K u| ≤ Real.sqrt 3 * |y-u| := by
  have hh := h.cone y u
  rw [abs_sub_comm u y] at hh
  exact abs_sub_le_iff.mpr ⟨by linarith only [hh],by linarith only [h.cone u y]⟩

theorem right_lipschitz (h : Hex K) : LipschitzWith (Real.sqrt 3).toNNReal (right K) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact h.right_lip _ _

theorem right_continuous (h : Hex K) : Continuous (right K) := h.right_lipschitz.continuous

theorem width_continuous (h : Hex K) : Continuous (width (K ∩ sector)) := by
  have he : width (K ∩ sector) = fun x => right K x - Real.sqrt 3*|x| := by
    ext x; unfold right; ring
  rw [he]
  exact h.right_continuous.sub (by fun_prop)

end Hex
end PlanarLJ.Cap.Slice
