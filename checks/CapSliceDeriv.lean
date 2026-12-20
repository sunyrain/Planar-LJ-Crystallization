import CapSliceAngular
import CapSliceRank
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

open Body Quant
variable {K : Set Pt} {s : ℝ}

private def bridge (K : Set Pt) (s y v : ℝ) :=
  ∫ r in (0:ℝ)..1, rows K v (y+(Y K s v-y)*r)

private theorem bridge_self (K : Set Pt) (s t : ℝ) :
    bridge K s (Y K s t) t = rows K t (Y K s t) := by
  simp [bridge,intervalIntegral.integral_const]

namespace Hex

private theorem continuous_bridge (h : Hex K) (s y : ℝ) : Continuous (bridge K s y) := by
  obtain ⟨M,b⟩ := h.bound
  let F := fun v r => rows K v (y+(Y K s v-y)*r)
  have h₀ (v : ℝ) : Continuous (F v) := by
    have he : Continuous (fun r : ℝ => y+(Y K s v-y)*r) := by fun_prop
    simpa only [F,Function.comp_def] using (h.rows_continuous v).comp he
  have h₁ (r : ℝ) : Continuous (fun v => F v r) := by
    have hc := h.continuous_Y s
    have he : Continuous (fun v : ℝ => (v,y+(Y K s v-y)*r)) := by fun_prop
    simpa only [F,Function.comp_def] using h.continuous_rows.comp he
  unfold bridge
  exact intervalIntegral.continuous_of_dominated_interval
    (F := F) (bound := fun _ => M) (μ := volume) (a := (0:ℝ)) (b := 1)
    (fun v => (h₀ v).aestronglyMeasurable)
    (fun v => Eventually.of_forall fun r _ => b.rows_cap h v (y+(Y K s v-y)*r))
    intervalIntegrable_const (Eventually.of_forall fun r _ => h₁ r)

private theorem bridge_eq (h : Hex K) (hs : s ∈ Set.Icc (0:ℝ) 1) (y v : ℝ) :
    (Y K s v-y)*bridge K s y v = s*(volume.real K/6)-cum (rows K v) y := by
  rw [← h.Y_order hs v,cum_sub (h.rows_target v).integrable,bridge,← smul_eq_mul,
    intervalIntegral.smul_integral_comp_add_mul,mul_zero,add_zero,mul_one,
    show y+(Y K s v-y) = Y K s v by ring]

/-- At fixed mass fraction the moving row has a derivative at every
angle. The average thickness between the old and new ordinates tends
to the strictly positive thickness of the original row. -/
theorem deriv_Y (h : Hex K) (hs : s ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    ∃ d : ℝ, HasDerivAt (Y K s) d t ∧
      Speed.Height (X K s t) (Y K s t) (reach (moving K t)) d := by
  let y := Y K s t
  let x := X K s t
  let R := reach (moving K t)
  let f := fun v => s*(volume.real K/6)-cum (rows K v) y
  let g := bridge K s y
  let L := (x^2+y^2-R^2)/2
  have hs' := Set.Ioo_subset_Icc_self hs
  have hy := h.Y_inside hs t
  have hf : HasDerivAt f L t := by
    convert (h.cum_deriv_angle hy.le).const_sub (s*(volume.real K/6)) using 1
    unfold L x X R y
    ring
  have hv : f t = 0 := sub_eq_zero.mpr (h.Y_order hs' t).symm
  have hg : Continuous g := h.continuous_bridge s y
  have he : g t = rows K t y := bridge_self K s t
  have hp : 0 < g t := he.symm ▸ (show 0 < rows K t y from (h.moved t).width_support.mpr hy)
  refine ⟨L*(g t)⁻¹,?_,?_⟩
  · have hd := deriv_zero_mul hf hv (hg.continuousAt.inv₀ hp.ne')
    apply (hd.const_add y).congr_of_eventuallyEq
    filter_upwards [(hg.tendsto t).eventually_const_lt hp] with v hv'
    have hh : (Y K s v-y)*g v = f v := h.bridge_eq hs' y v
    change Y K s v = y+f v*(g v)⁻¹
    rw [← hh,mul_inv_cancel_right₀ hv'.ne']
    ring
  · apply (h.moved t).height hy
    change 2*rows K t y*(L*(g t)⁻¹) = x^2+y^2-R^2
    rw [← he]
    unfold L
    field_simp

end Hex
end PlanarLJ.Cap.Slice
