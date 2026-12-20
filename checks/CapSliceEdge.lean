import CapSliceJoint
import CapSliceCalculus
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

open Body
variable {K : Set Pt} {s t y : ℝ}
local notation "k" => Real.sqrt 3

namespace Hex

private theorem edge (h : Hex K) (hy : |y| ≤ reach (moving K s)/2)
    (hv : |Real.sin (t-s)*right (moving K s) y + Real.cos (t-s)*y| ≤
      reach (moving K t)/2)
    (hdir : k * |Real.sin (t-s)| < Real.cos (t-s)) :
    Real.cos (t-s)*right (moving K s) y - Real.sin (t-s)*y =
      right (moving K t) (Real.sin (t-s)*right (moving K s) y + Real.cos (t-s)*y) := by
  let x := right (moving K s) y
  let a := Real.cos (t-s)
  let b := Real.sin (t-s)
  let v := b*x+a*y
  let d := right (moving K t) v - (a*x-b*y)
  have hh : (a*x-b*y,v) ∈ moving K t :=
    moving_mem ((h.moved s).right_mem hy).1 t
  refine le_antisymm ((h.moved t).le_right hh) (le_of_not_gt ?_)
  intro hd
  have hd' : 0 < d := sub_pos.mpr hd
  have hq := moving_mem ((h.moved t).right_mem hv).1 s
  have hu : (x+a*d,y-b*d) ∈ moving K s := by
    have he : rot (spinAt (s-t)) (right (moving K t) v,v) = (x+a*d,y-b*d) := by
      have hs : a^2+b^2 = 1 := Real.cos_sq_add_sin_sq _
      rw [show s-t = -(t-s) by ring]
      change rot (spinAt (-(t-s))) (right (moving K t) v,v) = _
      simp only [rot,spinAt,Real.cos_neg,Real.sin_neg]
      change (a*right (moving K t) v - -b*v,-b*right (moving K t) v + a*v) = _
      unfold d v
      ext <;> simp only <;> linarith only [congrArg (fun t => t*x) hs,congrArg (fun t => t*y) hs]
    rw [← he]
    exact hq
  have ht := (h.moved s).le_right hu
  have hl := (le_abs_self _).trans ((h.moved s).right_lip (y-b*d) y)
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos hd'] at hl
  change x + a*d ≤ right (moving K s) (y-b*d) at ht
  change right (moving K s) (y-b*d) - x ≤ k * (|b| * d) at hl
  change k * |b| < a at hdir
  linarith only [ht,hl,mul_lt_mul_of_pos_right hdir hd']

/-- A spatial differentiability point of the right graph gives an
angular differentiability point. In the original frame the shifted
ordinate has derivative `-X` irrespective of differentiability of the
unknown angular graph. -/
theorem right_deriv (h : Hex K) (hy : |y| < reach (moving K t)/2)
    (hd : DifferentiableAt ℝ (right (moving K t)) y) :
    HasDerivAt (fun s => right (moving K s) y)
      (-y - right (moving K t) y * deriv (right (moving K t)) y) t := by
  let x := fun s => right (moving K s) y
  let a := fun s => Real.cos (t-s)
  let b := fun s => Real.sin (t-s)
  let v := fun s => b s*x s+a s*y
  have hx : Continuous x := by
    simpa only [Function.comp_def,x] using h.continuous_right.comp
      (show Continuous (fun s : ℝ => (s,y)) by fun_prop)
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have hv : Continuous v := by unfold v; fun_prop
  have ha₀ : a t = 1 := by simp [a]
  have hb₀ : b t = 0 := by simp [b]
  have hv₀ : v t = y := by simp [v,hb₀,ha₀]
  have ht : HasDerivAt (fun s => t-s) (-1) t := (hasDerivAt_id' t).const_sub t
  have ha' : HasDerivAt a 0 t := by simpa [a] using ht.cos
  have hb' : HasDerivAt b (-1) t := by simpa [b] using ht.sin
  have hv' : HasDerivAt v (-x t) t := by
    simpa only [zero_mul,neg_one_mul,add_zero,v] using
      (deriv_zero_mul hb' hb₀ hx.continuousAt).add (ha'.mul_const y)
  have hg : HasDerivAt (right (moving K t)) (deriv (right (moving K t)) y) (v t) := by
    rw [hv₀]; exact hd.hasDerivAt
  have hd' := ((hg.comp t hv').add (hb'.mul_const y)).div ha' (by rw [ha₀]; norm_num)
  have hd'' : HasDerivAt (fun s => (right (moving K t) (v s) + b s*y)/a s)
      (-y - right (moving K t) y * deriv (right (moving K t)) y) t := by
    convert hd' using 1
    rw [ha₀]
    unfold x
    ring
  apply hd''.congr_of_eventuallyEq
  have h₁ : ∀ᶠ s in 𝓝 t, |y| < reach (moving K s)/2 :=
    ((h.continuous_reach.div_const 2).tendsto t).eventually_const_lt hy
  have h₂ : ∀ᶠ s in 𝓝 t, |v s| < reach (moving K t)/2 :=
    (hv.abs.tendsto t).eventually_lt_const (by rwa [hv₀])
  have h₃ : ∀ᶠ s in 𝓝 t, k*|b s| < a s :=
    ((continuous_const.mul hb.abs).tendsto t).eventually_lt (ha.tendsto t)
      (by simp [ha₀,hb₀])
  filter_upwards [h₁,h₂,h₃] with s hs hu hw
  have hpos : 0 < a s := lt_of_le_of_lt (by positivity) hw
  have hh : a s*x s-b s*y = right (moving K t) (v s) := h.edge hs.le hu.le hw
  change x s = _
  rw [eq_div_iff hpos.ne']
  linarith only [hh]

end Hex
end PlanarLJ.Cap.Slice
