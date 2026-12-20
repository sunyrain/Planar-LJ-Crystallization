import CapCalDensity
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

variable {μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {I : Interface G}
  {B : Bulk ℝ} {S : Surface ℝ} {c : Pt → ℝ} {κ : ℝ} {F : Pt → Pt → Pt} {φ : Pt → ℝ}

/-- The section of the sixth-root map need only be measurable.
On its graph each projection is continuous. -/
abbrev frameSet : Set ((Pt × Pt) × (Pt × Pt)) := {d |
  unit d.1.1 ∧ d.1.2 = Trace.root d.1.1 ∧ unit d.2.1 ∧ unit d.2.2}

abbrev Frames := ↥frameSet

private def frames (I : Interface G) (c : Pt → ℝ) (κ : ℝ) (d : Frames) :=
  cost I c κ d.val.1.1 d.val.2.1 d.val.2.2

private theorem continuous_frames (I : Interface G) (hb : B.correct)
    (hs : S.correct B Real.sqrt) (κ : ℝ) (x : Pt) :
    Continuous fun d : Frames => frames I S.c κ d x := by
  have hr : Continuous (fun d : Frames => Trace.root d.val.1.1) := by
    rw [show (fun d : Frames => Trace.root d.val.1.1) = (fun d => d.val.1.2) from
      funext fun d => d.property.2.1.symm]
    fun_prop
  have ha : Continuous (fun d : Frames => d.val.1.1) := by fun_prop
  have hu : Continuous perp := by unfold perp; fun_prop
  have hp (v : Frames → Pt) (hv : Continuous v) :
      Continuous (fun d => price S.c d.val.1.1 (v d)) := by
    apply (Trace.support_continuous hb hs.1 (Body.interior_bound hb hs)).comp
    change Continuous fun d : Frames => Rim.axes (Trace.root d.val.1.1) (v d)
    exact ((hv.fst.mul hr.fst).add (hv.snd.mul hr.snd)).prodMk
      ((hr.fst.mul hv.snd).sub (hr.snd.mul hv.fst))
  have hd (b v : Frames → Pt) (hb : Continuous b) (hv : Continuous v) :
      Continuous (fun d => |along (v d) (px I d.val.1.1 (b d)) (py I d.val.1.1 (b d)) x|) := by
    unfold along px py
    fun_prop
  have hw (v : Frames → Pt) (hv : Continuous v) :
      Continuous fun d : Frames => weight I S.c κ d.val.1.1 d.val.2.1 (v d) x := by
    have h₁ : Continuous (fun d : Frames => d.val.2.1) := by fun_prop
    have h₂ : Continuous (fun d => |along (v d) I.x.d I.y.d x|) := by unfold along; fun_prop
    exact (continuous_const.mul ((hd _ _ h₁ hv).add (hd _ _ (hu.comp h₁) hv))).add
      ((hp _ hv).mul h₂)
  have h₃ : Continuous (fun d : Frames => d.val.2.2) := by fun_prop
  exact (hw _ h₃).add (hw _ (hu.comp h₃))

namespace Family
variable [IsFiniteMeasure μ]

/-- Simultaneous localization over labels and both Euclidean frames. -/
theorem local_upper (H : Family S.c κ F) (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hz : Continuum.Field B I) (hφ : Test φ) (h₀ : ∀ x, 0 ≤ φ x) :
    functional F z φ ≤ ∫ x, φ x * density I S.c κ x ∂μ := by
  haveI : Nonempty Frames :=
    ⟨⟨((e₁,Trace.root e₁),(e₁,e₁)),first_unit,rfl,first_unit,first_unit⟩⟩
  apply Dominates.optimize (V := frames I S.c κ) (H.additive hb hs hz) _
    (continuous_frames I hb hs κ) (density_formula hz hb hs κ).1 _ hφ h₀
  · intro d
    exact H.dominates hb hs hz d.property.1 d.property.2.2.1 d.property.2.2.2
  filter_upwards [density_controls hz S.c κ] with x hx
  obtain ⟨a,b,v,ha,hb,hv,he⟩ := hx
  exact ⟨⟨((a,Trace.root a),(b,v)),ha,rfl,hb,hv⟩,he.le⟩

omit [IsFiniteMeasure μ] in
private theorem cutoff (H : Family S.c κ F) (hz : Continuum.Field B I) :
    ∃ φ : Pt → ℝ, Test φ ∧ (∀ x, φ x ∈ Set.Icc (0:ℝ) 1) ∧
      (fun x => totalRate F φ (z x) x) =ᵐ[volume] (fun x => div F (z x) x) := by
  obtain ⟨K,_,hk,hp⟩ := hz.bounded
  refine ⟨mask K 0,mask_test hk _,mask_range _ _,?_⟩
  filter_upwards [hp.values] with x hx
  rw [totalRate_eq]
  by_cases h : x ∈ K
  · have he := mask_one h 0
    rw [he.eq_of_nhds,diff,diff,he.fderiv_eq]
    simp
  rw [hx.2 h,div,H.origin_zero]
  simp

omit [IsFiniteMeasure μ] in
theorem integrable (H : Family S.c κ F) (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hz : Continuum.Field B I) : Integrable (fun x => div F (z x) x) := by
  obtain ⟨φ,hφ,_,he⟩ := H.cutoff hz
  exact (H.total_int hb hs hz hφ).congr he

/-- BV calibration inequality for arbitrary solid orientations. Neither
a chain rule at jumps nor a smooth choice of sixth roots is assumed. -/
theorem upper (H : Family S.c κ F) (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hz : Continuum.Field B I) :
    (∫ x, div F (z x) x) ≤ Trace.outsideCost S.c I + κ * Trace.insideCost I := by
  obtain ⟨φ,hφ,h₀,he⟩ := H.cutoff hz
  obtain ⟨hi,hh⟩ := density_formula hz hb hs κ
  rw [← integral_congr_ae he,← hh]
  apply (H.local_upper hb hs hz hφ (fun x => (h₀ x).1)).trans
  apply integral_mono_ae (weighted_int hi hφ) hi
  filter_upwards [density_nonneg I hb hs H.nonneg] with x hx
  exact mul_le_of_le_one_left hx (h₀ x).2

end Family

end PlanarLJ.Cap.Calibration
