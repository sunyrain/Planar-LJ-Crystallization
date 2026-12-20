import CapCalBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

variable {μ : Measure Pt} {f g A B φ : Pt → ℝ} {v : Pt} {t ε : ℝ}

/-- The absolute-value test may be replaced by a smooth multiplier
of magnitude at most one, even when the translating field is only L¹. -/
private theorem weighted_test (hf : Integrable f) (hφ : Test φ) {C : ℝ}
    (hu : ∀ ψ : Pt → ℝ, Test ψ → (∀ x, |ψ x| ≤ |φ x|) → (∫ x, ψ x*f x) ≤ C) :
    (∫ x, φ x*|f x|) ≤ C := by
  let u := hf.aestronglyMeasurable.mk f
  have hm : Measurable u := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let K := tsupport φ
  have hk : IsCompact K := hφ.cpt.isCompact
  have hs : MeasurableSet K := hk.measurableSet
  let b := fun x => if 0 ≤ u x then (1:ℝ) else -1
  let σ := K.indicator b
  have hb : Measurable b :=
    Measurable.ite (measurableSet_le measurable_const hm) measurable_const measurable_const
  have h₁ : ∀ x, |σ x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ K <;> simp [σ,hx,b]
    split <;> norm_num
  have hσ : Bounded σ := by
    refine ⟨(integrable_indicator_iff hs).mpr ?_,Eventually.of_forall h₁⟩
    have hi : IntegrableOn (fun _ => (1:ℝ)) K := integrableOn_const hk.measure_lt_top.ne
    apply hi.mono' hb.aestronglyMeasurable
    filter_upwards with x
    unfold b
    split <;> norm_num
  have he : (∫ x, φ x*|f x|) = ∫ x, σ x * (f x*φ x) := by
    apply integral_congr_ae
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk] with x hx
    change f x = u x at hx
    by_cases h : φ x = 0
    · simp [h]
    have hh : x ∈ K := subset_tsupport φ h
    rw [hx,show σ x = b x from Set.indicator_of_mem hh _]
    unfold b
    split
    · rename_i h'
      rw [abs_of_nonneg h']
      ring
    rename_i h'
    rw [abs_of_neg (lt_of_not_ge h')]
    ring
  rw [he]
  apply le_of_tendsto' (hσ.test_limit (int_test hf hφ))
  intro n
  have ht : Test (fun x => avg n σ x * φ x) :=
    ⟨(avg_smooth hσ.integrable n).mul hφ.smooth,hφ.cpt.mul_left⟩
  have hh (x : Pt) : |avg n σ x * φ x| ≤ |φ x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (avg_bound hσ.unit n x)
  simpa only [mul_assoc,mul_comm (φ _) (f _)] using hu _ ht hh

def along (v : Pt) (A B : Pt → ℝ) (x : Pt) := v.1*A x + v.2*B x

theorem along_integrable (H : Slope μ f A B) (v : Pt) :
    Integrable (along v A B) μ :=
  (H.fst.const_mul _).add (H.snd.const_mul _)

private theorem weighted_shift (H : Slope μ f A B) (hφ : Test φ) (h₀ : ∀ x, 0 ≤ φ x)
    (ht : 0 < t) (hu : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ y,
      φ (y - s • (t • v)) ≤ φ y + ε) :
    (∫ x, φ x * |f (x+t • v)-f x|) ≤
      t * ((∫ x, φ x * |along v A B x| ∂μ) + ε*(∫ x, |along v A B x| ∂μ)) := by
  have hi : Integrable (fun x => f (x+t • v)-f x) := (H.field.comp_add_right _).sub H.field
  apply weighted_test hi hφ
  intro ψ hψ hψ'
  obtain ⟨s,hs,he⟩ := H.translate hψ (t • v)
  have hj := (along_integrable H v).abs
  have hk : Integrable (fun y => φ y * |along v A B y|) μ := by
    simp_rw [mul_comm (φ _)]
    exact int_test hj hφ
  rw [he,← integral_const_mul ε,← integral_add hk (hj.const_mul ε),← integral_const_mul]
  apply (neg_le_abs _).trans
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((hk.add (hj.const_mul ε)).const_mul t)
  filter_upwards with x
  change ‖ψ (x-s • (t • v))*((t • v).1*A x+(t • v).2*B x)‖ ≤
    t * (φ x*|along v A B x|+ε*|along v A B x|)
  have hh : |ψ (x - s • (t • v))| ≤ φ x + ε :=
    (hψ' _).trans ((abs_of_nonneg (h₀ _)).trans_le (hu s hs x))
  have hl : (t • v).1*A x+(t • v).2*B x = t * along v A B x := by
    simp only [along,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [Real.norm_eq_abs,hl,abs_mul,abs_mul,abs_of_pos ht,← add_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (abs_nonneg _)) ht.le

def directionalCost (μ : Measure Pt) (φ : Pt → ℝ) (v : Pt) (A B : Pt → ℝ) :=
  ∫ x, φ x * |along v A B x| ∂μ

theorem step_small (v : Pt) : Tendsto (fun n => Smooth.step n • v) atTop (𝓝 0) := by
  simpa only [zero_smul] using step_zero.smul_const v

/-- Uniformly weighted directional translation bound. It has constant
one and does not require differentiability of the translated field. -/
theorem quotient_bound (H : Slope μ f A B) (hφ : Test φ) (h₀ : ∀ x, 0 ≤ φ x)
    (v : Pt) (he : 0 < ε) :
    ∀ᶠ n in atTop, (∫ x, φ x * |f (x + Smooth.step n • v)-f x|) ≤
      Smooth.step n * (directionalCost μ φ v A B + ε) := by
  let L := ∫ x, |along v A B x| ∂μ
  have hl : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  let δ := ε / (L+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuous_iff.mp
    (hφ.cpt.uniformContinuous_of_continuous hφ.smooth.continuous) δ hd
  filter_upwards [(step_small v).eventually (Metric.ball_mem_nhds _ hr)] with n hn
  have hs (s : ℝ) (h : s ∈ Set.Ioo (0:ℝ) 1) (y : Pt) :
      φ (y-s • (Smooth.step n • v)) ≤ φ y + δ := by
    rw [dist_zero_right] at hn
    have hh : dist (y-s • (Smooth.step n • v)) y < r := by
      rw [dist_comm,dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos h.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) h.2.le).trans_lt hn
    have hw := hu hh
    rw [Real.dist_eq] at hw
    linarith only [(le_abs_self _).trans hw.le]
  apply (weighted_shift H hφ h₀ (step_pos n) hs).trans
  apply mul_le_mul_of_nonneg_left _ (step_pos n).le
  apply add_le_add le_rfl
  change δ*L ≤ ε
  have hδ : δ*(L+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [hd,hδ]

end PlanarLJ.Cap.Calibration
