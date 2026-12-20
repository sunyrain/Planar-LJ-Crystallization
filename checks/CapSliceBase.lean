import CapBody
import CapQuantBase
import Mathlib.Analysis.Convex.Slope
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

variable {K : Set Pt} {x y : ℝ}

/-- Horizontal fibres, parametrised by the second coordinate. -/
def fiber (K : Set Pt) (y : ℝ) := {x : ℝ | (x,y) ∈ K}
def width (K : Set Pt) (y : ℝ) := volume.real (fiber K y)
def low (K : Set Pt) := sInf (Prod.snd '' K)
def high (K : Set Pt) := sSup (Prod.snd '' K)

theorem fiber_compact (hk : IsCompact K) (y : ℝ) : IsCompact (fiber K y) :=
  (hk.image continuous_fst).of_isClosed_subset
    (hk.isClosed.preimage (continuous_id.prodMk (continuous_const (y := y))))
      (fun x hx => ⟨(x,y),hx,rfl⟩)

theorem fiber_convex (hc : Convex ℝ K) (y : ℝ) : Convex ℝ (fiber K y) := by
  intro x hx z hz a b ha hb he
  have h := hc (show (x,y) ∈ K from hx) (show (z,y) ∈ K from hz) ha hb he
  have hh : a • (x,y) + b • (z,y) = (a • x + b • z,y) := by
    refine Prod.ext rfl ?_
    change a*y + b*y = y
    rw [← add_mul,he,one_mul]
  rw [hh] at h
  exact h

theorem fiber_segment (hk : IsCompact K) (hc : Convex ℝ K) (hy : (fiber K y).Nonempty) :
    fiber K y = Set.Icc (sInf (fiber K y)) (sSup (fiber K y)) := by
  have hh := fiber_compact hk y
  exact Set.Subset.antisymm
    (fun _ hx => ⟨csInf_le hh.bddBelow hx,le_csSup hh.bddAbove hx⟩)
    ((fiber_convex hc y).ordConnected.out (hh.sInf_mem hy) (hh.sSup_mem hy))

theorem width_eq (hk : IsCompact K) (hc : Convex ℝ K) (hy : (fiber K y).Nonempty) :
    width K y = sSup (fiber K y) - sInf (fiber K y) := by
  have hh := fiber_compact hk y
  rw [width]
  conv_lhs => rw [fiber_segment hk hc hy]
  exact Real.volume_real_Icc_of_le (csInf_le hh.bddBelow (hh.sSup_mem hy))

theorem le_width (hk : IsCompact K) (hc : Convex ℝ K) {l u : ℝ}
    (hl : (l,y) ∈ K) (hu : (u,y) ∈ K) : u-l ≤ width K y := by
  have hh := fiber_compact hk y
  rw [width_eq hk hc ⟨l,hl⟩]
  exact sub_le_sub (le_csSup hh.bddAbove hu) (csInf_le hh.bddBelow hl)

theorem width_measurable (hm : MeasurableSet K) : Measurable (width K) :=
  (measurable_measure_prodMk_right (μ := volume) hm).ennreal_toReal

theorem width_nonneg (K : Set Pt) (y : ℝ) : 0 ≤ width K y := measureReal_nonneg

private theorem width_repr (hm : MeasurableSet K) :
    width K = fun y => ∫ x : ℝ, K.indicator (fun _ => (1:ℝ)) (x,y) := by
  funext y
  have he : (fun x => K.indicator (fun _ => (1:ℝ)) (x,y)) =
      (fiber K y).indicator (fun _ => (1:ℝ)) := by
    funext x
    simp only [Set.indicator,fiber,Set.mem_setOf_eq]
  rw [he,integral_indicator (show MeasurableSet (fiber K y) from measurable_prodMk_right hm),
    setIntegral_const,smul_eq_mul,mul_one]
  rfl

private theorem indicator_integrable (hk : IsCompact K) :
    Integrable (K.indicator (fun _ => (1:ℝ))) (volume.prod volume) :=
  (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)

theorem width_integrable (hk : IsCompact K) : Integrable (width K) := by
  rw [width_repr hk.measurableSet]
  exact (indicator_integrable hk).integral_prod_right

theorem width_integral (hk : IsCompact K) : (∫ y, width K y) = volume.real K := by
  rw [width_repr hk.measurableSet,← integral_prod_symm _ (indicator_integrable hk),
    integral_indicator hk.measurableSet,setIntegral_const,smul_eq_mul,mul_one]
  rfl

end PlanarLJ.Cap.Slice
