import CapSliceMotion
import CapSpeed
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

open Body Quant
variable {K : Set Pt} {x y s t d : ℝ}
local notation "k" => Real.sqrt 3

namespace Hex

theorem tip_up (h : Hex K) : (k*reach K/2,reach K/2) ∈ K := by
  have hp := half_pos h.reach_pos
  have hm := (h.base_mem (y := reach K/2) (abs_of_pos hp).le).1
  rwa [abs_of_pos hp,← mul_div_assoc] at hm

theorem tip_down (h : Hex K) : (k*reach K/2,-(reach K/2)) ∈ K := by
  have hp := half_pos h.reach_pos
  have hm := (h.base_mem (y := -(reach K/2)) (by rw [abs_neg,abs_of_pos hp])).1
  rwa [abs_neg,abs_of_pos hp,← mul_div_assoc] at hm

theorem lower_right (h : Hex K) (hy : |y| ≤ reach K/2) : k*reach K ≤ 2*right K y := by
  have hseg : y ∈ _root_.segment ℝ (-(reach K/2)) (reach K/2) := by
    rw [segment_eq_Icc (by linarith only [h.reach_pos])]
    exact abs_le.mp hy
  obtain ⟨a,b,ha,hb,he,rfl⟩ := hseg
  have hm := h.convex h.tip_down h.tip_up ha hb he
  have hh := h.le_right (x := a*(k*reach K/2)+b*(k*reach K/2))
    (y := a • (-(reach K/2)) + b • (reach K/2)) hm
  linarith only [hh,congrArg (fun t => t*(k*reach K)) he]

private theorem k2 : k^2 = 3 := Real.sq_sqrt (by norm_num)

/-- The chord between a point and its next rotation intersects the
upper boundary ray at height `√3*(x²+y²)/(4x)`. -/
theorem orbit_chord (h : Hex K) (hz : (x,y) ∈ K) (hc : k*|y| < x) :
    k*(x^2+y^2) ≤ 2*x*reach K := by
  have hp : 0 < x := lt_of_le_of_lt (by positivity) hc
  have hk : 0 < k := by positivity
  let a := (x+k*y)/(2*x)
  let b := (x-k*y)/(2*x)
  let u := k*(x^2+y^2)/(4*x)
  have ha : 0 ≤ a := div_nonneg
    (by linarith only [hc,mul_le_mul_of_nonneg_left (neg_le_abs y) hk.le]) (by positivity)
  have hb : 0 ≤ b := div_nonneg
    (by linarith only [hc,mul_le_mul_of_nonneg_left (le_abs_self y) hk.le]) (by positivity)
  have he : a+b = 1 := by unfold a b; field_simp; ring
  have hm := h.convex hz (h.advance_mem hz) ha hb he
  have hh : a • (x,y)+b • advance (x,y) = (k*u,u) := by
    ext <;> simp only [a,b,u,advance,spin,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul] <;> field_simp <;>
      linarith only [congrArg (fun t => t*x^2) k2,congrArg (fun t => t*y^2) k2,
        congrArg (fun t => t*x*y) k2]
  rw [hh] at hm
  have hu : 0 ≤ u := by unfold u; positivity
  have hm' : (k*u,u) ∈ K ∩ sector :=
    ⟨hm,show k*|u| ≤ k*u by rw [abs_of_nonneg hu]⟩
  have hf : k*(x^2+y^2) ≤ reach K/2*(4*x) :=
    (div_le_iff₀ (by positivity : 0 < 4*x)).mp ((le_abs_self u).trans (h.height_bound hm'))
  linarith only [hf]

theorem height (h : Hex K) (hy : |y| < reach K/2)
    (hd : 2*width (K ∩ sector) y*d = (right K y)^2+y^2-(reach K)^2) :
    Speed.Height (right K y) y (reach K) d := by
  have hh : k*|y| < right K y := lt_add_of_pos_right _ (h.width_support.mpr hy)
  refine ⟨hh,h.orbit_chord (h.right_mem hy.le).1 hh,h.lower_right hy.le,?_⟩
  simpa only [right,add_sub_cancel_left] using hd

end Hex
end PlanarLJ.Cap.Slice
