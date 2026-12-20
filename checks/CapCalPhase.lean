import CapCalCut
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

variable {μ : Measure Pt} [IsFiniteMeasure μ] {z : Pt → Pt} {G : Gradient μ z}
  {I : Interface G} {B : Bulk ℝ} {S : Surface ℝ} {E : Set Pt} {b : Pt}

private theorem strict_split {A D : Set Pt} (hs : S.correct B Real.sqrt)
    (ha : Knothe.Source A) (hd : Knothe.Source D) (hv : B.b ≤ volume.real A + volume.real D) :
    leading B Real.sqrt S < 2 * √(S.A * volume.real A) + 2 * √(S.A * volume.real D) := by
  have h₀ := hs.2.1
  have h₁ := ha.pos
  have h₂ := hd.pos
  have hm := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv h₀.le)
  unfold leading
  apply (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans_lt
  have hq : 0 < √(S.A * volume.real A) * √(S.A * volume.real D) := by positivity
  have hp : 0 ≤ √(S.A * volume.real A) + √(S.A * volume.real D) := by positivity
  rw [← mul_add]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
  nlinarith only [hq,Real.sq_sqrt (mul_pos h₀ h₁).le,Real.sq_sqrt (mul_pos h₀ h₂).le]

private theorem side (h : Supplies S) (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hz : Continuum.Field B I) (ht : Trace.insideCost I = 0)
    (hh : Trace.outsideCost S.c I = leading B Real.sqrt S)
    (hE : Knothe.Source E) (hv : volume.real E = B.b)
    (he : ∀ᵐ x, solid z x = E.indicator (fun _ => (1:ℝ)) x)
    (hu : unit b) {f : Pt → ℝ} (hf : Integrable f) (hf' : ∀ x, f x = dot b (z x)) (t : ℝ) :
    (∀ᵐ x ∂volume.restrict E, t ≤ f x) ∨ (∀ᵐ x ∂volume.restrict E, f x ≤ t) := by
  let g := hf.aestronglyMeasurable.mk f
  have hg : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have heq : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  let A := E ∩ {x | g x < t}
  let D := E ∩ {x | t ≤ g x}
  have ha : MeasurableSet A := hE.meas.inter (measurableSet_lt hg measurable_const)
  have hd : MeasurableSet D := hE.meas.inter (measurableSet_le measurable_const hg)
  have hbd : Bornology.IsBounded D := hE.bounded.subset Set.inter_subset_left
  have hba : Bornology.IsBounded A := hE.bounded.subset Set.inter_subset_left
  by_cases h₁ : volume A = 0
  · left
    have hx : ∀ᵐ x, x ∉ A := by simpa only [ae_iff,not_not] using h₁
    filter_upwards [ae_restrict_of_ae hx,ae_restrict_of_ae heq,ae_restrict_mem hE.meas]
      with x hx hy hx'
    rw [hy]
    exact le_of_not_gt fun h' => hx ⟨hx',h'⟩
  by_cases h₂ : volume D = 0
  · right
    have hx : ∀ᵐ x, x ∉ D := by simpa only [ae_iff,not_not] using h₂
    filter_upwards [ae_restrict_of_ae hx,ae_restrict_of_ae heq,ae_restrict_mem hE.meas]
      with x hx hy hx'
    rw [hy]
    exact (lt_of_not_ge (fun h' => hx ⟨hx',h'⟩)).le
  have hs₁ : Knothe.Source A := ⟨ha,hba,ENNReal.toReal_pos h₁ hba.measure_lt_top.ne⟩
  have hs₂ : Knothe.Source D := ⟨hd,hbd,ENNReal.toReal_pos h₂ hbd.measure_lt_top.ne⟩
  have hvol : B.b ≤ volume.real A + volume.real D := by
    have heu : A ∪ D = E := by
      ext x
      exact ⟨fun h => h.elim (fun h' => h'.1) (fun h' => h'.1),fun hx =>
        (lt_or_ge (g x) t).imp (fun h' => ⟨hx,h'⟩) (fun h' => ⟨hx,h'⟩)⟩
    rw [← hv,← heu]
    exact measureReal_union_le A D
  exfalso
  apply (strict_split hs hs₁ hs₂ hvol).not_ge
  rw [← hh]
  apply h.split_lower hb hs hz ht hs₁ hs₂ hu (t := t)
  · filter_upwards [ae_restrict_of_ae he,ae_restrict_of_ae heq,ae_restrict_mem ha] with x hx hy hx'
    exact ⟨hx.trans (Set.indicator_of_mem hx'.1 _),by rw [← hf',hy]; exact hx'.2⟩
  filter_upwards [ae_restrict_of_ae he,ae_restrict_of_ae heq,ae_restrict_mem hd] with x hx hy hx'
  exact ⟨hx.trans (Set.indicator_of_mem hx'.1 _),by rw [← hf',hy]; exact hx'.2⟩

private theorem coordinate (h : Supplies S) (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hz : Continuum.Field B I) (ht : Trace.insideCost I = 0)
    (hh : Trace.outsideCost S.c I = leading B Real.sqrt S)
    (hE : Knothe.Source E) (hv : volume.real E = B.b)
    (he : ∀ᵐ x, solid z x = E.indicator (fun _ => (1:ℝ)) x)
    (hu : unit b) {f : Pt → ℝ} (hf : Integrable f) (hf' : ∀ x, f x = dot b (z x)) :
    ∃ t : ℝ, ∀ᵐ x ∂volume.restrict E, f x = t := by
  let t := (∫ x in E, f x) / volume.real E
  have hi : IntegrableOn (fun _ => t) E := integrableOn_const hE.bounded.measure_lt_top.ne
  have heq : (∫ x in E, f x) = ∫ _ in E, t := by
    rw [setIntegral_const,smul_eq_mul]
    exact (mul_div_cancel₀ _ hE.pos.ne').symm
  refine ⟨t,?_⟩
  rcases side h hb hs hz ht hh hE hv he hu hf hf' t with h₁|h₂
  · exact ((integral_eq_iff_of_ae_le hi hf.integrableOn h₁).mp heq.symm).symm
  exact (integral_eq_iff_of_ae_le hf.integrableOn hi h₂).mp heq

/-- At zero interior cost the two coordinate means are sharp thresholds.
Each coordinate lies on one side of its mean and hence is constant. -/
theorem Supplies.phase (h : Supplies S) (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hz : Continuum.Field B I) (ht : Trace.insideCost I = 0)
    (he : Trace.outsideCost S.c I = leading B Real.sqrt S) :
    ∃ q : Pt, unit q ∧ ∀ᵐ x, z x = origin ∨ z x = q := by
  obtain ⟨E,hE,hv,hu⟩ := solid_source hb hz
  obtain ⟨u,ha⟩ := coordinate h hb hs hz ht he hE hv hu first_unit hz.integrable.fst
    (fun x => by simp [e₁,dot])
  obtain ⟨v,hb'⟩ := coordinate h hb hs hz ht he hE hv hu second_unit hz.integrable.snd
    (fun x => by simp [e₂,dot])
  have hq : ∀ᵐ x ∂volume.restrict E, z x = (u,v) :=
    (ha.and hb').mono fun _ hx => Prod.ext hx.1 hx.2
  have hn : volume E ≠ 0 := fun hn => hE.pos.ne' (by rw [Measure.real,hn,ENNReal.toReal_zero])
  obtain ⟨x,hx,hx',hx''⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn
    (hq.and (ae_restrict_of_ae hu))
  have hunit : unit (u,v) := by
    rw [← hx']
    exact hx''.trans (Set.indicator_of_mem hx _)
  obtain ⟨_,_,_,hp⟩ := hz.bounded
  refine ⟨(u,v),hunit,?_⟩
  filter_upwards [(ae_restrict_iff' hE.meas).mp hq,hu,hp.values] with y hy hy' hy''
  by_cases h : y ∈ E
  · exact Or.inr (hy h)
  left
  rw [Set.indicator_of_notMem h] at hy'
  exact hy''.1.resolve_right fun hh => zero_ne_one (hy'.symm.trans hh)

end PlanarLJ.Cap.Calibration
