import CapCalRegularize
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

variable {μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {I : Interface G}
  {B : Bulk ℝ} {S : Surface ℝ} {c : Pt → ℝ} {κ : ℝ} {F : Pt → Pt → Pt}
  {f g : Pt → ℝ} {E : Set Pt}

theorem solid_source (hb : B.correct) (hz : Continuum.Field B I) :
    ∃ E : Set Pt, Knothe.Source E ∧ volume.real E = B.b ∧
      ∀ᵐ x, solid z x = E.indicator (fun _ => (1:ℝ)) x := by
  obtain ⟨K,C,hk,hp⟩ := hz.bounded
  have hi := (bounded_parts hp hz.integrable).2.2.integrable
  let u := hi.aestronglyMeasurable.mk (solid z)
  let E := K ∩ {x | u x = 1}
  have hm : MeasurableSet E := hk.measurableSet.inter (measurableSet_eq_fun
    hi.aestronglyMeasurable.stronglyMeasurable_mk.measurable measurable_const)
  have he : ∀ᵐ x, solid z x = E.indicator (fun _ => (1:ℝ)) x := by
    filter_upwards [hp.values,solid_range hp,hi.aestronglyMeasurable.ae_eq_mk] with x hx hu ha
    change solid z x = u x at ha
    by_cases h : x ∈ E
    · rw [Set.indicator_of_mem h,ha]
      exact h.2
    rw [Set.indicator_of_notMem h]
    rcases hu with hu|hu
    · exact hu
    have hn : x ∉ K := fun hh => h ⟨hh,ha.symm.trans hu⟩
    simp [solid,hx.2 hn,norm2,dot,origin]
  have hv := hz.volume
  erw [volumeOf,← integral_congr_ae (solid_norm hp),integral_congr_ae he,
    integral_indicator_const _ hm,smul_eq_mul,mul_one] at hv
  exact ⟨E,⟨hm,hk.isBounded.subset Set.inter_subset_left,hv.symm ▸ hb.1⟩,hv,he⟩

theorem source_int (h : Knothe.Source E) (a : ℝ) :
    Integrable (E.indicator fun _ => a) :=
  (integrable_indicator_iff h.meas).mpr (integrableOn_const h.bounded.measure_lt_top.ne)

theorem set_weak {T : Pt → Pt} {a : ℝ} (hm : MeasurableSet E)
    (h : ∀ w : Pt → ℝ, Test w → (∀ x, 0 ≤ w x) →
      a * (∫ x in E, w x) ≤ -(∫ x, diff e₁ w x * (T x).1 + diff e₂ w x * (T x).2)) :
    Weak T (E.indicator fun _ => a) := by
  intro w hw hn
  apply le_trans _ (h w hw hn)
  rw [← integral_indicator hm,← integral_const_mul]
  exact le_of_eq (integral_congr_ae (Eventually.of_forall fun x => by
    by_cases hx : x ∈ E <;> simp [hx,mul_comm]))

theorem weighted_average_int (hf : Bounded f) (hg : Integrable g) (n : ℕ) :
    Integrable (fun x => f x * Push.Chain.avg n g x) := by
  have hi : Integrable (Push.Chain.avg n g) :=
    hg.integrable_convolution mult (kernel_test n).integrable
  exact hi.bdd_mul' hf.integrable.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hf.unit : ∀ᵐ x, ‖f x‖ ≤ 1)

theorem Raw.weak_upper [IsFiniteMeasure μ] (H : Raw S.c κ F)
    (hb : B.correct) (hs : S.correct B Real.sqrt) (hz : Continuum.Field B I)
    (hg : Integrable g) (hw : ∀ q, unit q → Weak (F q) g) :
    (∫ x, solid z x * g x) ≤ Trace.outsideCost S.c I + κ * Trace.insideCost I := by
  obtain ⟨K,C,hk,hp⟩ := hz.bounded
  have hi := (bounded_parts hp hz.integrable).2.2
  apply le_of_tendsto' (average_test_limit hi hg)
  intro n
  have hf := H.family hb hs n
  apply le_trans _ (hf.upper hb hs hz)
  apply integral_mono_ae (weighted_average_int hi hg n) (hf.integrable hb hs hz)
  filter_upwards [hp.values] with x hx
  rcases hx.1 with h|h
  · rw [solid,h,div,hf.origin_zero]
    norm_num [origin,norm2,dot]
  rw [show solid z x = 1 from h,one_mul]
  exact (hw _ h).average (H.bounded hb hs h) n x

theorem source_scale (h : Knothe.Source E) (hs : S.correct B Real.sqrt) :
    ∃ τ : ℝ, 0 < τ ∧ S.A = τ^2 * volume.real E ∧
      2 * τ * volume.real E = 2 * √(S.A * volume.real E) := by
  have ha := hs.2.1
  have hv := h.pos
  let τ := √(S.A / volume.real E)
  have ht : 0 < τ := by unfold τ; positivity
  have he : S.A = τ^2 * volume.real E := by
    unfold τ
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hv.ne']
  refine ⟨τ,ht,he,?_⟩
  rw [he,show τ^2 * volume.real E * volume.real E = (τ*volume.real E)^2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

/-- Uniform lower divergence on a source suffices at all orientations.
The same phase Lipschitz constant survives smoothing and passage to BV. -/
theorem Supplies.comparison (h : Supplies S) (hb : B.correct) (hs : S.correct B Real.sqrt) :
    Continuum.ComparisonLaw B S := by
  intro μ _ z G I hz
  obtain ⟨E,hE,hv,he⟩ := solid_source hb hz
  obtain ⟨τ,ht,ha,hc⟩ := source_scale hE hs
  obtain ⟨κ,F,hκ,hf,hw⟩ := h E hE τ ht ha
  refine ⟨κ,hκ,?_⟩
  apply le_trans _ (hf.weak_upper hb hs hz (source_int hE (2*τ))
    fun q hq => set_weak hE.meas (hw q hq))
  have hh : (∫ x, solid z x * E.indicator (fun _ => 2*τ) x) = 2*τ * volume.real E := by
    rw [mul_comm (2*τ),← smul_eq_mul (volume.real E),← integral_indicator_const (2*τ) hE.meas]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
    by_cases hu : x ∈ E <;> simp [hu]
  rw [hh,hc,hv,leading]

end PlanarLJ.Cap.Calibration
