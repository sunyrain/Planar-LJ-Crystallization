import CapCalProject
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

variable {B : Bulk ℝ} {S : Surface ℝ} {F : Pt → Pt → Pt} {κ : ℝ}
  {a b v : Pt} {φ f : Pt → ℝ} {μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {I : Interface G}

def displacement (φ f : Pt → ℝ) (h : Pt) (x : Pt) := φ x * |f (x+h)-f x|

theorem displacement_int (hφ : Test φ) (hf : Integrable f) (h : Pt) :
    Integrable (displacement φ f h) :=
  weighted_int ((hf.comp_add_right h).sub hf).abs hφ

namespace Family

private theorem shift_int (H : Family S.c κ F) (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hz : Continuum.Field B I) (hφ : Test φ) (hv : unit v) (h : Pt) :
    Integrable (fun x => probe F φ v (z (x+h)) x) := by
  obtain ⟨_,_,_,hp⟩ := hz.bounded
  have hm := H.probe_measurable hφ (hz.integrable.comp_add_right h) v 0
  simp only [add_zero] at hm
  apply (hφ.integrable.abs.mul_const 2).mono' hm
  filter_upwards [(measurePreserving_add_right volume h).quasiMeasurePreserving.ae hp.values]
    with x hx
  rw [probe,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (H.coord_bound hb hs hx.1 hv _) (abs_nonneg _)

private theorem transfer (H : Family S.c κ F) (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hz : Continuum.Field B I) (hφ : Test φ) (hv : unit v) (n : ℕ) :
    Smooth.step n * (∫ x, quotient F φ v z n x) =
      ∫ x, (probe F φ v (z (x+Smooth.step n • (-v))) x-probe F φ v (z x) x) := by
  let t := Smooth.step n
  have ht : 0 < t := step_pos n
  have h₁ := H.shift_int hb hs hz hφ hv (t • (-v))
  have h₂ := H.shift_int hb hs hz hφ hv 0
  simp only [add_zero] at h₂
  rw [integral_sub h₁ h₂,← integral_add_right_eq_self
    (fun x => probe F φ v (z (x+t • (-v))) x) (t • v)]
  have h₃ : Integrable (fun x => probe F φ v (z x) (x+t • v)) := by
    simpa only [smul_neg,add_neg_cancel_right] using h₁.comp_add_right (t • v)
  simp only [smul_neg,add_neg_cancel_right]
  rw [← integral_sub h₃ h₂,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  exact mul_div_cancel₀ _ ht.ne'

variable [IsFiniteMeasure μ]

theorem increment_bound (H : Family S.c κ F) (hB : B.correct) (hs : S.correct B Real.sqrt)
    (hz : Continuum.Field B I) (hφ : Test φ) (h₀ : ∀ x, 0 ≤ φ x)
    (ha : unit a) (hb : unit b) (hv : unit v) (n : ℕ) :
    let h := Smooth.step n • (-v)
    Smooth.step n * (∫ x, quotient F φ v z n x) ≤
      κ * ((∫ x, displacement φ (fun y => residual a b (z y)) h x) +
        ∫ x, displacement φ (fun y => residual a (perp b) (z y)) h x) +
      price S.c a v * (∫ x, displacement φ (solid z) h x) := by
  intro h
  obtain ⟨_,_,_,hp⟩ := hz.bounded
  have hi := displacement_int hφ (projection hz a b).field h
  have hj := displacement_int hφ (projection hz a (perp b)).field h
  have hk := displacement_int hφ (solid_slope hz).field h
  have hm := H.shift_int hB hs hz hφ hv 0
  simp only [add_zero] at hm
  rw [H.transfer hB hs hz hφ hv,← integral_add hi hj,← integral_const_mul,
    ← integral_const_mul (price S.c a v)]
  erw [← integral_add ((hi.add hj).const_mul κ) (hk.const_mul _)]
  apply integral_mono_ae ((H.shift_int hB hs hz hφ hv h).sub hm) _
  · filter_upwards [hp.values,(measurePreserving_add_right volume h).quasiMeasurePreserving.ae
      hp.values] with x hq hu
    have hh := (le_abs_self _).trans (H.increment hB hs ha hb hv hu.1 hq.1 x)
    apply (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hh (h₀ x)).trans_eq ?_)
    · simp only [Pi.sub_apply,probe,mul_sub]
    simp only [displacement,solid,Pi.add_apply]
    ring
  exact ((hi.add hj).const_mul κ).add (hk.const_mul _)

omit [IsFiniteMeasure μ] in
private theorem displacement_bound {A C : Pt → ℝ} (H : Slope μ f A C) (hφ : Test φ) (h₀ : ∀ x, 0 ≤ φ x)
    (v : Pt) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, (∫ x, displacement φ f (Smooth.step n • (-v)) x) ≤
      Smooth.step n * (directionalCost μ φ v A C + δ) := by
  have he (x : Pt) : along (-v) A C x = -along v A C x := by
    simp only [along,Prod.fst_neg,Prod.snd_neg]
    ring
  simpa only [directionalCost,he,abs_neg,displacement] using quotient_bound H hφ h₀ (-v) hd

/-- Local directional calibration with three freely chosen unit labels:
a freezes a solid value, b chooses a basis of the label plane and v
chooses the direction of differentiation in the physical plane. -/
theorem directional (H : Family S.c κ F) (hB : B.correct) (hs : S.correct B Real.sqrt)
    (hz : Continuum.Field B I) (hφ : Test φ) (h₀ : ∀ x, 0 ≤ φ x)
    (ha : unit a) (hb : unit b) (hv : unit v) :
    (∫ x, rate F φ v (z x) x) ≤ ∫ x, φ x * weight I S.c κ a b v x ∂μ := by
  rw [← work_eq hz _ _ hφ]
  have hh := (H.directional_limit hB hs hz hφ hv).2.2
  let L := 2*κ+price S.c a v
  have hL : Tendsto (fun ε => work I S.c κ φ a b v + L*ε) (𝓝[>] (0:ℝ))
      (𝓝 (work I S.c κ φ a b v)) := by
    have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (ht.const_mul L).const_add (work I S.c κ φ a b v)
  apply ge_of_tendsto hL
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  apply le_of_tendsto hh
  filter_upwards [displacement_bound (projection hz a b) hφ h₀ v he,
    displacement_bound (projection hz a (perp b)) hφ h₀ v he,
    displacement_bound (solid_slope hz) hφ h₀ v he] with n hi hj hk
  apply le_of_mul_le_mul_left _ (step_pos n)
  apply (H.increment_bound hB hs hz hφ h₀ ha hb hv n).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hi hj) H.nonneg)
    (mul_le_mul_of_nonneg_left hk (price_pos hB hs a hv).le)).trans_eq
  unfold L work
  ring

end Family

end PlanarLJ.Cap.Calibration
