import CapPushTrace
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

open Metric

/-- Points of full occupation density. The balls are squares for the
coordinate norm. The normalization by r² in Pure is equivalent to
normalization by area, as in mem_densityOne_iff below. -/
def densityOne (z : Pt → Pt) : Set Pt := {p | Pure (solid z) p 1}

variable {μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {K : Set Pt} {C : ℝ}
  {p : Pt} {f g : Pt → ℝ}

private theorem no_vacuum_at_one [IsFiniteMeasure μ] (hi : Bounded f) (hg : Measurable g)
    (h : Mean μ f g) : ∀ᵐ p ∂μ, g p = 1 → ¬ Pure f p 0 := by
  let S := {p | g p = 1} ∩ {p | Tendsto (fun j => avg j f p) atTop (𝓝 0)}
  have hs : MeasurableSet S := (measurableSet_eq_fun hg measurable_const).inter
    (measurableSet_tendsto (𝓝 0) (fun j => (avg_smooth hi.integrable j).continuous.measurable))
  have hl : Tendsto (fun j => ∫ x in S, avg j f x ∂μ) atTop (𝓝 (∫ _ in S, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1) _ (integrable_const _)
    · intro j
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact avg_bound hi.unit j x
    · filter_upwards [ae_restrict_mem hs] with x hx
      exact hx.2
    intro j
    exact (avg_smooth hi.integrable j).continuous.aestronglyMeasurable
  have he (F : Pt → ℝ) : (∫ x, S.indicator (fun _ => (1:ℝ)) x * F x ∂μ) =
      ∫ x in S, F x ∂μ := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ S <;> simp [hx]
  have hw := h.weak _ ((memLp_const (1:ℝ)).indicator hs)
  simp_rw [he] at hw
  have hh : (∫ x in S, g x ∂μ) = ∫ _ in S, (1:ℝ) ∂μ :=
    setIntegral_congr_fun hs (fun _ hx => hx.1)
  rw [hh,setIntegral_const,smul_eq_mul,mul_one] at hw
  rw [integral_zero] at hl
  have hzero : μ.real S = 0 := tendsto_nhds_unique hw (hl.mono_left tail_le)
  have hn : ∀ᵐ x ∂μ, x ∉ S := by
    apply ae_iff.mpr
    simpa only [not_not,Set.setOf_mem_eq] using
      ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right (measure_ne_top μ S)
  filter_upwards [hn] with x hx h₁ h₀
  exact hx ⟨h₁,h₀.avg_tendsto hi.integrable⟩

variable [IsFiniteMeasure μ]

private theorem pure_at_flat (hi : ∀ᵐ x, f x = 0 ∨ f x = 1)
    {U W : Pt → ℝ} (hs : Slope μ f U W) (hu : Flat μ U p) (hw : Flat μ W p)
    (hx : U p = 0) (hy : W p = 0) (h₀ : ¬ Pure f p 0) : Pure f p 1 := by
  by_contra h₁
  have hm : Mixed f p e₁ := by
    have ht : Mixed f p 0 := hs.mixed hi hu hw one_pos (by simpa using hx) (by simpa using hy)
    intro δ hd
    filter_upwards [ht δ hd] with r hr A B hA hB ha hb _
    exact hr A B hA hB ha hb (fun _ _ _ _ => by simp [dot])
  have hv := vacuum_share hs.field hi (by norm_num [unit,norm2,dot,e₁]) hm h₀ h₁
  have hr := hs.vacuum hs.field (χ := f) (by
    filter_upwards [hi] with y h
    exact h.imp (fun h => ⟨h,h⟩) id) hv hu hw hx hy
  apply h₀
  simpa only [Pure,sub_zero] using hr

omit [IsFiniteMeasure μ] in
private theorem has_active (hg : 0 < G.size p) :
    G.a.d p ≠ 0 ∨ G.b.d p ≠ 0 ∨ G.c.d p ≠ 0 ∨ G.d.d p ≠ 0 := by
  by_contra! h
  simp [Gradient.size,h.1,h.2.1,h.2.2.1,h.2.2.2] at hg

theorem Gradient.ae_flat (G : Gradient μ z) (H : Profile K C z) (hz : Integrable z)
    (hg : Integrable g μ) : ∀ᵐ p ∂G.variation, Flat μ g p := by
  obtain ⟨hf,hh,_⟩ := bounded_parts H hz
  apply (ae_withDensity_iff G.size_measurable.ennreal_ofReal).mpr
  filter_upwards [G.a.ae_flat hf.unit hg,G.b.ae_flat hh.unit hg,
    G.c.ae_flat hf.unit hg,G.d.ae_flat hh.unit hg] with x ha hb hc hd hx
  exact (has_active (ENNReal.ofReal_pos.mp (pos_of_ne_zero hx))).elim ha
    (fun h => h.elim hb (fun h => h.elim hc hd))

namespace Interface

variable (I : Interface G)

omit [IsFiniteMeasure μ] in
private theorem average_off : ∀ᵐ p ∂G.variation, p ∉ I.rim → I.average p = 1 := by
  apply (ae_withDensity_iff G.size_measurable.ennreal_ofReal).mpr
  filter_upwards [I.law,I.inactive] with p h h' hp hn
  obtain ⟨hx,hy⟩ := h' hn
  by_contra he
  obtain ⟨ha,hb⟩ := h.1.constant hx he
  obtain ⟨hc,hd⟩ := h.2.constant hy he
  simp [Gradient.size,ha,hb,hc,hd] at hp

/-- The complement of the half-average interface is precisely the
measure-theoretic interior, up to the full variation of the label. -/
theorem rim_compl_ae (H : Profile K C z) (hz : Integrable z) :
    I.rimᶜ =ᵐ[G.variation] densityOne z := by
  have hi := (bounded_parts H hz).2.2
  have hx : ∀ᵐ p ∂G.variation, p ∈ I.rim → ¬ Pure (solid z) p 1 :=
    (ae_restrict_iff' I.rim_meas).mp (I.no_pure hi (by norm_num))
  have hac : G.variation ≪ μ := withDensity_absolutelyContinuous μ _
  filter_upwards [hx,I.average_off,hac.ae_le I.inactive,
    hac.ae_le (no_vacuum_at_one hi I.average_meas I.mean),
    G.ae_flat H hz I.x.integrable,G.ae_flat H hz I.y.integrable]
    with p hp hu hv hw ha hb
  apply propext
  constructor
  · intro h
    obtain ⟨hx,hy⟩ := hv h
    exact pure_at_flat (solid_range H) (I.slope hi.integrable) ha hb hx hy (hw (hu h))
  exact fun h ht => hp ht h

theorem variation_inside (H : Profile K C z) (hz : Integrable z) :
    G.variation I.rimᶜ = G.variation (densityOne z) :=
  measure_congr (I.rim_compl_ae H hz)

theorem real_inside (H : Profile K C z) (hz : Integrable z) :
    G.variation.real I.rimᶜ = G.variation.real (densityOne z) :=
  congrArg ENNReal.toReal (I.variation_inside H hz)

theorem restrict_inside (H : Profile K C z) (hz : Integrable z) :
    G.variation.restrict I.rimᶜ = G.variation.restrict (densityOne z) :=
  Measure.restrict_congr_set (I.rim_compl_ae H hz)

include I in
theorem no_vacuum (H : Profile K C z) (hz : Integrable z) :
    ∀ᵐ p ∂G.variation, ¬ Pure (solid z) p 0 := by
  have hi := (bounded_parts H hz).2.2
  have hx : ∀ᵐ p ∂G.variation, p ∈ I.rim → ¬ Pure (solid z) p 0 :=
    (ae_restrict_iff' I.rim_meas).mp (I.no_pure hi (by norm_num))
  have hac : G.variation ≪ μ := withDensity_absolutelyContinuous μ _
  filter_upwards [hx,I.average_off,hac.ae_le (no_vacuum_at_one hi I.average_meas I.mean)]
    with p hp hu hv
  exact (em (p ∈ I.rim)).elim hp (fun h => hv (hu h))

include I in
theorem variation_carried (H : Profile K C z) (hz : Integrable z) (hk : IsCompact K) :
    ∀ᵐ p ∂G.variation, p ∈ K := by
  filter_upwards [I.no_vacuum H hz] with p hp
  by_contra h
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hk.isClosed.isOpen_compl.mem_nhds h)
  apply hp
  intro δ hd
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have he : (∫ x in closedBall p t, |solid z x-0|) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae H.values,ae_restrict_mem measurableSet_closedBall]
      with x hx ht'
    have hm := hs (closedBall_subset_ball ht.2 ht')
    simp [solid,hx.2 hm,norm2,dot,origin]
  rw [he]
  positivity

end Interface

/-- The density-one condition depends only on a measurable representative
of the occupied set. The ratio uses actual area, at all positive radii. -/
theorem mem_densityOne_iff {E : Set Pt} (hm : MeasurableSet E)
    (he : ∀ᵐ x, solid z x = E.indicator (fun _ => (1:ℝ)) x) :
    p ∈ densityOne z ↔ Tendsto
      (fun r : ℝ => volume.real (closedBall p r ∩ E) / volume.real (closedBall p r))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have h (r : ℝ) (hr : 0 < r) :
      dist (volume.real (closedBall p r ∩ E) / volume.real (closedBall p r)) 1 =
        (∫ x in closedBall p r, |solid z x-1|) / (4*r^2) := by
    have hi := Blow.const_on p r
    have hf : (∫ x in closedBall p r, |solid z x-1|) =
        ∫ x in closedBall p r, 1 - E.indicator (fun _ => (1:ℝ)) x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae he] with x hx
      rw [hx]
      by_cases hh : x ∈ E <;> simp [hh]
    have hn : 0 ≤ (∫ x in closedBall p r, |solid z x-1|) := integral_nonneg fun _ => abs_nonneg _
    rw [hf,integral_sub hi (hi.indicator hm),setIntegral_indicator hm,setIntegral_const,
      setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one,Window.square_area _ hr.le] at hn ⊢
    rw [Real.dist_eq,abs_sub_comm,← div_self (by positivity : 4*r^2 ≠ 0),← sub_div,
      abs_of_nonneg (div_nonneg hn (by positivity))]
  rw [Metric.tendsto_nhds]
  constructor
  · intro hp δ hd
    filter_upwards [hp δ hd,self_mem_nhdsWithin] with r hr hr'
    change 0 < r at hr'
    rw [h r hr',div_lt_iff₀ (by positivity : 0 < 4*r^2)]
    exact hr.trans_lt (by nlinarith [mul_pos hd (sq_pos_of_pos hr')])
  intro hp δ hd
  filter_upwards [hp (δ/4) (by positivity),self_mem_nhdsWithin] with r hr hr'
  change 0 < r at hr'
  rw [h r hr',div_lt_iff₀ (by positivity : 0 < 4*r^2)] at hr
  exact hr.le.trans_eq (by ring)

private theorem oscillation_closed (hf : Integrable f) (d a b : ℝ) :
    IsClosed {p | ∀ r : ℝ, 0 < r → r < b →
      (∫ x in closedBall p r, |f x-d|) ≤ a*r^2} := by
  apply isClosed_of_closure_subset
  intro p hp r hr hr'
  have ht : Tendsto (fun t : ℝ => a*t^2) (𝓝[>] r) (𝓝 (a*r^2)) :=
    (continuousAt_const.mul (continuousAt_id.pow 2)).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT hr'] with t ht'
  obtain ⟨q,hq,hp'⟩ := Metric.mem_closure_iff.mp hp (t-r) (sub_pos.mpr ht'.1)
  have hs : closedBall p r ⊆ closedBall q t := fun x hx =>
    mem_closedBall.mpr ((dist_triangle x p q).trans (by linarith [mem_closedBall.mp hx]))
  have hi : IntegrableOn (fun x => |f x-d|) (closedBall q t) :=
    (hf.integrableOn.sub (integrableOn_const (isCompact_closedBall q t).measure_lt_top.ne)).abs
  exact (setIntegral_mono_set hi (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ hx => hs hx)).trans (hq t (hr.trans ht'.1) ht'.2)

theorem Pure.measurableSet (hf : Integrable f) (d : ℝ) :
    MeasurableSet {p | Pure f p d} := by
  let S (i j : ℕ) := {p | ∀ r : ℝ, 0 < r → r < Smooth.step j →
    (∫ x in closedBall p r, |f x-d|) ≤ Smooth.step i*r^2}
  have he : {p | Pure f p d} = ⋂ i, ⋃ j, S i j := by
    ext p
    rw [Set.mem_iInter]
    constructor
    · intro hp i
      obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hp _ (step_pos i))
      obtain ⟨j,hj⟩ := (step_zero.eventually (gt_mem_nhds hb)).exists
      exact Set.mem_iUnion.mpr ⟨j,fun _ hr hr' => hb' ⟨hr,(hr'.trans hj).le⟩⟩
    intro hp δ hd
    obtain ⟨i,hi⟩ := (step_zero.eventually (gt_mem_nhds hd)).exists
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hp i)
    filter_upwards [Ioo_mem_nhdsGT (step_pos j)] with r hr
    exact (hj r hr.1 hr.2).trans (mul_le_mul_of_nonneg_right hi.le (sq_nonneg _))
  rw [he]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
    (oscillation_closed hf d _ _).measurableSet

theorem densityOne_measurable (H : Profile K C z) (hz : Integrable z) :
    MeasurableSet (densityOne z) :=
  Pure.measurableSet (bounded_parts H hz).2.2.integrable 1

end Chain
end PlanarLJ.Cap.Push
