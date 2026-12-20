import CapCalRank
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

variable {μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {I : Interface G}
  {B : Bulk ℝ} {S : Surface ℝ} {c : Pt → ℝ} {κ : ℝ}

def charge (I : Interface G) (c : Pt → ℝ) (κ : ℝ) (x : Pt) :=
  if x ∈ I.rim then Trace.price c I x else κ

def density (I : Interface G) (c : Pt → ℝ) (κ : ℝ) (x : Pt) :=
  G.size x * charge I c κ x

private theorem jump_ae (I : Interface G) :
    ∀ᵐ x ∂μ, G.size x ≠ 0 → x ∈ I.rim → I.Jump x := by
  have h : ∀ᵐ x ∂G.variation, x ∈ I.rim → I.Jump x := (ae_restrict_iff' I.rim_meas).mp I.jump
  rw [Gradient.variation,ae_withDensity_iff G.size_measurable.ennreal_ofReal] at h
  filter_upwards [h] with x hx hn
  exact hx (ENNReal.ofReal_pos.mpr
    (lt_of_le_of_ne (show 0 ≤ G.size x from Real.sqrt_nonneg _) (Ne.symm hn))).ne'

private theorem charge_formula [IsFiniteMeasure μ] (hz : Continuum.Field B I) (hb : B.correct)
    (hs : S.correct B Real.sqrt) (κ : ℝ) :
    Integrable (charge I S.c κ) G.variation ∧
      (∫ x, charge I S.c κ x ∂G.variation) =
        Trace.outsideCost S.c I + κ * Trace.insideCost I := by
  haveI := hz.finite
  haveI : IsFiniteMeasure I.perimeter := by unfold Interface.perimeter; infer_instance
  have hi : IntegrableOn (Trace.price S.c I) I.rim G.variation :=
    Trace.price_integrable (I := I) hb hs.1 (Body.interior_bound hb hs)
  have hx := (integrable_indicator_iff I.rim_meas).mpr hi
  have hy := (integrable_const (μ := G.variation) κ).indicator I.rim_meas.compl
  have he : charge I S.c κ = fun x => I.rim.indicator (Trace.price S.c I) x +
      I.rimᶜ.indicator (fun _ => κ) x := by
    ext x
    by_cases h : x ∈ I.rim <;> simp [charge,h]
  rw [he,integral_add hx hy,integral_indicator I.rim_meas,
    integral_indicator_const κ I.rim_meas.compl,smul_eq_mul,mul_comm _ κ]
  exact ⟨hx.add hy,rfl⟩

theorem density_formula [IsFiniteMeasure μ] (hz : Continuum.Field B I) (hb : B.correct)
    (hs : S.correct B Real.sqrt) (κ : ℝ) :
    Integrable (density I S.c κ) μ ∧
      (∫ x, density I S.c κ x ∂μ) =
        Trace.outsideCost S.c I + κ * Trace.insideCost I := by
  have h := charge_formula hz hb hs κ
  rw [Gradient.variation,integrable_withDensity_iff_integrable_smul'
    G.size_measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul G.size_measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  have hn (x : Pt) : 0 ≤ G.size x := Real.sqrt_nonneg _
  simpa only [ENNReal.toReal_ofReal (hn _),smul_eq_mul,density] using h

theorem density_nonneg (I : Interface G) (hb : B.correct)
    (hs : S.correct B Real.sqrt) (hκ : 0 ≤ κ) :
    ∀ᵐ x ∂μ, 0 ≤ density I S.c κ x := by
  filter_upwards [jump_ae I] with x hx
  by_cases hn : G.size x = 0
  · simp [density,hn]
  apply mul_nonneg (show 0 ≤ G.size x from Real.sqrt_nonneg _)
  unfold charge
  split
  · rename_i h
    exact (Trace.price_pos (Body.interior_bound hb hs) (hx hn h)).le
  exact hκ

theorem density_controls [IsFiniteMeasure μ] (hz : Continuum.Field B I)
    (c : Pt → ℝ) (κ : ℝ) :
    ∀ᵐ x ∂μ, ∃ a b v : Pt, unit a ∧ unit b ∧ unit v ∧
      cost I c κ a b v x = density I c κ x := by
  obtain ⟨_,_,_,hp⟩ := hz.bounded
  filter_upwards [jump_ae I,G.rank hp hz.integrable,I.inactive,I.size_eq] with x hx hr hi he
  by_cases h : x ∈ I.rim
  · by_cases hn : G.size x = 0
    · have hm := he h
      rw [hn,eq_comm,Real.sqrt_eq_zero (by positivity)] at hm
      obtain ⟨b,v,hb,hv,hc⟩ := cost_inside (I := I) (x := x)
        (by nlinarith only [hm,sq_nonneg (I.y.d x)]) (by nlinarith only [hm,sq_nonneg (I.x.d x)]) hr c κ
      exact ⟨e₁,b,v,first_unit,hb,hv,by simp [hc,density,hn]⟩
    have hj := hx hn h
    exact ⟨I.phase x,e₁,I.normal x,hj.phase,first_unit,hj.normal,by
      rw [cost_rim hj,density,charge,if_pos h,mul_comm]⟩
  obtain ⟨b,v,hb,hv,hc⟩ := cost_inside (hi h).1 (hi h).2 hr c κ
  exact ⟨e₁,b,v,first_unit,hb,hv,by rw [hc,density,charge,if_neg h,mul_comm]⟩

end PlanarLJ.Cap.Calibration
