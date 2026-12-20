import CapKnotDrive
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Knothe
open Smooth Quant Slice
open Body
open scoped ContDiff

variable {E K : Set Pt} {g l : ℝ → ℝ} {a b τ : ℝ} {w : Pt → ℝ}
  {T L R : Pt → Pt} {u v : Pt} {t : ℝ}

def above (u : Pt) (t : ℝ) := {p : Pt | t < dot u p}
def below (u : Pt) (t : ℝ) := (above u t)ᶜ

def upper (E : Set Pt) (u : Pt) (t : ℝ) := E ∩ above u t
def lower (E : Set Pt) (u : Pt) (t : ℝ) := E ∩ below u t

theorem above_meas (u : Pt) (t : ℝ) : MeasurableSet (above u t) :=
  (isOpen_lt continuous_const (show Continuous (dot u) by unfold dot; fun_prop)).measurableSet

theorem below_meas (u : Pt) (t : ℝ) : MeasurableSet (below u t) :=
  (above_meas u t).compl

namespace Source
variable (hf : Source E)
include hf

theorem lower_meas (u : Pt) (t : ℝ) : MeasurableSet (lower E u t) :=
  hf.meas.inter (below_meas u t)

theorem upper_meas (u : Pt) (t : ℝ) : MeasurableSet (upper E u t) :=
  hf.meas.inter (above_meas u t)

theorem below_eq (hu : unit u) (t : ℝ) :
    volume.real (lower E u t) =
      cum (width (rot (u.2,-u.1) ⁻¹' E)) t := by
  let v : Pt := (u.2,-u.1)
  have hv : unit v := by simpa [unit,v,norm2,dot,add_comm] using hu
  let D := rot v ⁻¹' E
  have hD : Source D := rot_source hv hf
  have h (p : Pt) : dot u (rot v p) = p.2 := by
    have hh : u.1*u.1+u.2*u.2 = 1 := hu
    simp only [v,dot,rot]
    linear_combination p.2 * hh

  have he : rot v ⁻¹' lower E u t = Prod.snd ⁻¹' Set.Iic t ∩ D := by
    ext p
    simp [lower,below,above,D,h,and_comm]
  have hh := congrArg (fun μ : Measure ℝ => μ (Set.Iic t)) hD.snd_map
  simp only [Measure.map_apply measurable_snd measurableSet_Iic,
    Measure.restrict_apply (measurable_snd measurableSet_Iic),
    hD.width_density.law_apply measurableSet_Iic] at hh
  rw [measureReal_def,← rot_preimage hv,he,hh]
  exact ENNReal.toReal_ofReal (hD.width_density.bounds t).1

theorem quantile (hu : unit u) {q : ℝ} (hq : 0 < q) (hh : q < volume.real E) :
    ∃ t, volume.real (lower E u t) = q := by
  let v : Pt := (u.2,-u.1)
  have hv : unit v := by simpa [unit,v,norm2,dot,add_comm] using hu
  have hD := rot_source hv hf
  have hi := hD.width_density.integrable
  have ha : q < ∫ y, width (rot v ⁻¹' E) y := by
    rw [hD.width_integral,measureReal_def,rot_preimage hv]
    exact hh
  obtain ⟨a,h₁⟩ := ((cum_bot hi).eventually_lt_const hq).exists
  obtain ⟨b,h₂⟩ := ((cum_top hi).eventually_const_lt ha).exists
  have hab : a ≤ b := le_of_not_gt fun h =>
    (h₁.trans h₂).not_ge (hD.width_density.mono h.le)
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc hab (cum_continuous hi).continuousOn
    (show q ∈ Set.Icc _ _ from ⟨h₁.le,h₂.le⟩)
  exact ⟨t,(hf.below_eq hu t).trans ht⟩

omit hf in
theorem split_integral {w : Pt → ℝ} (hw : IntegrableOn w E) (u : Pt) (t : ℝ) :
    (∫ p in upper E u t, w p) + (∫ p in lower E u t, w p) = ∫ p in E, w p := by
  have hh := integral_add_compl (above_meas u t) hw
  rwa [Measure.restrict_restrict (above_meas u t),
    Measure.restrict_restrict (above_meas u t).compl,Set.inter_comm _ E,
    Set.inter_comm _ E] at hh

theorem cut (hu : unit u) {q : ℝ} (hq : 0 < q) (hh : q < volume.real E) :
    ∃ t, Source (lower E u t) ∧ Source (upper E u t) ∧
      volume.real (lower E u t) = q ∧ volume.real (upper E u t) = volume.real E - q := by
  obtain ⟨t,ht⟩ := hf.quantile hu hq hh
  have hi : IntegrableOn (fun _ => (1:ℝ)) E := integrableOn_const hf.bounded.measure_lt_top.ne
  have hs := split_integral hi u t
  simp only [setIntegral_const,smul_eq_mul,mul_one,ht] at hs
  have ha := eq_sub_of_add_eq hs
  exact ⟨t,⟨hf.lower_meas u t,hf.bounded.subset Set.inter_subset_left,ht ▸ hq⟩,
    ⟨hf.upper_meas u t,hf.bounded.subset Set.inter_subset_left,
      (sub_pos.mpr hh).trans_eq ha.symm⟩,ht,ha⟩

end Source

end PlanarLJ.Cap.Knothe
