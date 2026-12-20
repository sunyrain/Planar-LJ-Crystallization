import CapKnotGate
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Knothe
open Smooth Quant Slice
open Body
open scoped ContDiff

variable {E K : Set Pt} {g l : ℝ → ℝ} {a b τ : ℝ} {w : Pt → ℝ}
  {T L R : Pt → Pt} {u v : Pt} {t : ℝ}

/-- Cut a field on the side it points towards. The derivative of the
smooth cutoff has a favourable sign. Consequently it never needs a
dominating function as the transition layer collapses. -/
theorem Drives.on_side {s : Bool} (h : Drives E τ T) (hE : E ⊆ side s u t)
    (hT : ∀ p, facing s u (T p)) (hw : Test w) (hn : ∀ p, 0 ≤ w p) :
    2*τ * (∫ p in E, w p) ≤ -∫ p in side s u t, work T w p := by
  have ha := gate_limit (hw.integrable.integrableOn (s:=E)) s u t
  rw [Measure.restrict_restrict (side_meas s u t),Set.inter_eq_right.mpr hE] at ha
  apply le_of_tendsto_of_tendsto' (ha.const_mul (2*τ))
    (gate_limit (h.integrable hw) s u t).neg
  intro n
  have ht := gate_test hw s u t n
  apply le_trans (h.law ht (fun p => mul_nonneg (hn p) (gate_range s u t n p).1))
  apply neg_le_neg
  have hi : Integrable (fun p => work T w p * gate s u t n p) :=
    (h.integrable hw).norm.mono'
      ((h.integrable hw).aestronglyMeasurable.mul
        (gate_smooth s u t n).continuous.aestronglyMeasurable)
      (Eventually.of_forall (gate_norm s u t n _))
  apply integral_mono hi (h.integrable ht)
  intro p
  obtain ⟨d,hd,hp⟩ := gate_deriv s u t n p (T p)
  have he := (along_line ht p (T p)).unique ((along_line hw p (T p)).mul hd)
  simp only [zero_smul,add_zero] at he
  dsimp only [work]
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg (hn p) (hp (hT p)))

def splice (u : Pt) (t : ℝ) (L R : Pt → Pt) (p : Pt) :=
  if t < dot u p then R p else L p

theorem Drives.splice (hL : Drives (Knothe.lower E u t) τ L) (hR : Drives (upper E u t) τ R)
    (hl : ∀ p, dot u (L p) ≤ 0) (hr : ∀ p, 0 ≤ dot u (R p)) :
    Drives E τ (Knothe.splice u t L R) := by
  refine ⟨Measurable.ite (above_meas u t) hR.measurable hL.measurable,?_,?_⟩
  · obtain ⟨A,hA⟩ := hL.bounded
    obtain ⟨B,hB⟩ := hR.bounded
    refine ⟨max A B,fun p => ?_⟩
    unfold Knothe.splice
    split
    · exact le_max_of_le_right (hB p)
    exact le_max_of_le_left (hA p)
  intro w hw hn
  have ha := hR.on_side (s:=true) (u:=u) (t:=t) Set.inter_subset_right hr hw hn
  have hb := hL.on_side (s:=false) (u:=u) (t:=t) Set.inter_subset_right hl hw hn
  have he : work (Knothe.splice u t L R) w = (above u t).indicator (work R w) +
      (below u t).indicator (work L w) := by
    ext p
    by_cases hp : t < dot u p <;> simp [work,Knothe.splice,above,below,hp]
  rw [← Source.split_integral hw.integrable.integrableOn u t,mul_add,he]
  simp only [Pi.add_apply]
  rw [integral_add ((hR.integrable hw).indicator (above_meas u t))
      ((hL.integrable hw).indicator (below_meas u t)),integral_indicator (above_meas u t),
    integral_indicator (below_meas u t),neg_add]
  exact add_le_add ha hb

end PlanarLJ.Cap.Knothe
