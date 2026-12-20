import CapTraceSupport
import CapTraceWeight
import CapPushSurface
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Trace

open Classical Metric
variable {B : Bulk ℝ} {c : Pt → ℝ} {Y : ℕ → Layer} {μ : Measure Pt} {A D : Set Pt}
  {q : ℝ}

open Rim Push.Chain

variable {z : Pt → Pt} {G : Gradient μ z} {I : Interface G} {x : Pt}

def price (c : Pt → ℝ) (I : Interface G) (x : Pt) :=
  supportValue c (axes (root (I.phase x)) (I.normal x))

def outsideCost (c : Pt → ℝ) (I : Interface G) := ∫ x, price c I x ∂I.perimeter

def insideCost (I : Interface G) := G.variation.real I.rimᶜ

theorem price_measurable (hb : B.correct) (hc : CellLaw B Real.sqrt c)
    (hi : InteriorBound c) (I : Interface G) : Measurable (price c I) := by
  have ha : Continuous (fun p : Pt × Pt => axes p.1 p.2) := by
    unfold axes dot cross
    fun_prop
  exact (support_continuous hb hc hi).measurable.comp
    (ha.measurable.comp ((root_measurable.comp I.phase_meas).prodMk I.normal_measurable))

theorem price_pos (hi : InteriorBound c) (hj : I.Jump x) : 0 < price c I x :=
  (support_bounds hi (axes_unit (root_unit _) hj.normal)).1

theorem price_integrable [IsFiniteMeasure I.perimeter] (hb : B.correct)
    (hc : CellLaw B Real.sqrt c) (hi : InteriorBound c) :
    Integrable (price c I) I.perimeter := by
  apply (integrable_const (7179/5000 : ℝ)).mono' (price_measurable hb hc hi I).aestronglyMeasurable
  filter_upwards [I.jump] with x hx
  rw [Real.norm_eq_abs,abs_of_pos (price_pos hi hx)]
  exact (support_upper hb hc hi (axes_unit (root_unit _) hx.normal)).le

def Regular (I : Interface G) :=
  ∀ᵐ x ∂I.perimeter, ∃ hn : unit (I.normal x),
    let V := viewing x (I.phase x) (I.normal x) hn
    V.Trace z ∧ Density I.perimeter V 1

theorem Regular.exterior [IsFiniteMeasure I.perimeter] (hr : Regular I)
    (hb : B.correct) (hc : CellLaw B Real.sqrt c) (hi : InteriorBound c) :
    Exterior c z I.rimᶜ (weightedCost I.perimeter (price c I)) := by
  have hf := price_integrable (I := I) hb hc hi
  have hn : ∀ᵐ x ∂I.perimeter, 0 ≤ price c I x := I.jump.mono fun _ h => (price_pos hi h).le
  apply (cost_ac I.perimeter (price c I)).ae_le
  filter_upwards [hr,I.ae_rim,differentiates_ae hf,I.jump] with x hx hx' hd hj
  obtain ⟨hu,ht,hv⟩ := hx
  exact ⟨fun he => he hx',viewing x (I.phase x) (I.normal x) hu,rfl,ht,
    price c I x,price_pos hi hj,(support_bounds hi (axes_unit (root_unit _) hu)).2,
    hv.weighted hf hn hd⟩

theorem Regular.boundary [IsFiniteMeasure I.perimeter] {h : ℕ → ℕ} {e : ℝ}
    {J : KernelData B} (hr : Regular I) (hy : Confined B h Y e) (hb : B.correct)
    (hm : Margin J) (hc : CellLaw B Real.sqrt c)
    (hz : Smooth.Converges (Smooth.tags h Y) z) :
    Boundary B c Y I.rimᶜ (outsideCost c I) := by
  have hi := interior_direct hb (J.comparison hb) hc
  have hf := price_integrable (I := I) hb hc hi
  have hn : ∀ᵐ x ∂I.perimeter, 0 ≤ price c I x := I.jump.mono fun _ h => (price_pos hi h).le
  haveI := cost_finite hf hn
  have he := (hr.exterior hb hc hi).boundary (testable hy hb hm hz)
  rw [cost_set hf hn MeasurableSet.univ,setIntegral_univ] at he
  exact he

end Trace

end PlanarLJ.Cap
