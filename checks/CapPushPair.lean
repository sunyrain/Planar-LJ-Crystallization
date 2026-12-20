import CapPushPositive
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

open Metric
open Classical

variable {A B : Set Pt} {p : Pt} {r d : ℝ}

/-- Estimate a product of two masses by integrating one-variable
translation bounds over the difference set. The same proof works for
oriented pairs and for unrestricted pairs. -/
theorem pair_integral {U W : Pt → ℝ} {P : Pt → Prop} {J : Pt → Pt → ℝ}
    (hr : 0 < r) (hd : 0 < d) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : A ⊆ closedBall p r) (hb : B ⊆ closedBall p r)
    (hu : IntegrableOn U A) (hw : IntegrableOn W B)
    (ho : ∀ x ∈ A, ∀ y ∈ B, P (x-y))
    (hj : ∀ h : Pt, ‖h‖ ≤ 2*r → P h → Integrable (J h) ∧ (∀ y, 0 ≤ J h y) ∧
      (∀ᵐ y, U (y+h)*W y ≤ J h y) ∧ (∫ y in closedBall p r, J h y) ≤ d) :
    (∫ x in A, U x) * (∫ y in B, W y) ≤ 16*r^2*d := by
  let u := A.indicator U
  let w := B.indicator W
  let S := closedBall (0:Pt) (2*r)
  have hs : MeasurableSet S := measurableSet_closedBall
  have hi : Integrable u := (integrable_indicator_iff hA).mpr hu
  have ht : Integrable (fun t => w (-t)) := ((integrable_indicator_iff hB).mpr hw).comp_neg
  have he : (∫ h, mix u (fun y => w (-y)) h) = (∫ x in A, U x) * (∫ y in B, W y) := by
    rw [mix,integral_convolution mult hi ht,integral_neg_eq_self w volume,
      integral_indicator hA,integral_indicator hB]
    rfl
  have he' : (∫ h, S.indicator (fun _ => d) h) = 16*r^2*d := by
    rw [integral_indicator_const d hs,smul_eq_mul,Window.square_area (0:Pt) (by positivity)]
    ring
  rw [← he,← he']
  have hv : Integrable (S.indicator fun _ => d) :=
    (integrable_indicator_iff hs).mpr (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  apply integral_mono_ae (hi.integrable_convolution mult ht) hv
  filter_upwards [(hi.convolution_integrand mult ht).prod_right_ae] with h hh
  change Integrable (fun y => u y * w (-(h-y))) at hh
  have hf : Integrable (fun y => u (y+h)*w y) := by
    simpa only [neg_sub,add_sub_cancel_right] using hh.comp_add_right h
  change mix u (fun y => w (-y)) h ≤ _
  rw [mix_eq,← integral_add_right_eq_self (fun y => u y * w (-(h-y))) h]
  simp only [neg_sub,add_sub_cancel_right]
  by_cases hy : ∃ y, y+h ∈ A ∧ y ∈ B
  · obtain ⟨y,hy,hz⟩ := hy
    have hv' : ‖h‖ ≤ 2*r := by
      have ht' := (dist_triangle (y+h) p y).trans
        (add_le_add (mem_closedBall.mp (ha hy)) (mem_closedBall'.mp (hb hz)))
      rw [dist_eq_norm,add_sub_cancel_left] at ht'
      simpa only [two_mul] using ht'
    have hp : P h := by simpa only [add_sub_cancel_left] using ho _ hy _ hz
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hj h hv' hp
    rw [Set.indicator_of_mem (show h ∈ S by simpa [S,mem_closedBall] using hv')]
    apply le_trans _ h₃
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_mono_ae hf (h₀.indicator measurableSet_closedBall)
    filter_upwards [h₂] with x hx
    have hn : 0 ≤ (closedBall p r).indicator (J h) x :=
      Set.indicator_nonneg (fun _ _ => h₁ _) _
    by_cases h₄ : x+h ∈ A
    · by_cases h₅ : x ∈ B
      · rw [Set.indicator_of_mem (hb h₅)]
        simpa only [u,w,Set.indicator_of_mem h₄,Set.indicator_of_mem h₅] using hx
      simp only [w,Set.indicator_of_notMem h₅,mul_zero]
      exact hn
    simp only [u,Set.indicator_of_notMem h₄,zero_mul]
    exact hn
  have hz (y : Pt) : u (y+h)*w y = 0 := by
    by_cases hx : y+h ∈ A
    · simp [w,show y ∉ B from fun h' => hy ⟨y,hx,h'⟩]
    simp [u,hx]
  simp_rw [hz,integral_zero]
  exact Set.indicator_nonneg (fun _ _ => hd.le) h

variable {μ : Measure Pt} [IsFiniteMeasure μ] {f χ U W : Pt → ℝ}

theorem Slope.mixed (H : Slope μ χ U W) (hu : ∀ᵐ x, χ x = 0 ∨ χ x = 1)
    (ha : Flat μ U p) (hb : Flat μ W p) {n : Pt} {k : ℝ} (hk : 0 < k)
    (hx : U p = k*n.1) (hy : W p = k*n.2) : Mixed χ p n := by
  intro δ hd
  filter_upwards [H.one_sided ha hb (by positivity : 0 < δ/16),self_mem_nhdsWithin]
    with r hr hr' S T hS hT hs ht ho
  have hr₀ : 0 < r := hr'
  let J := fun h y => max (χ (y+h)-χ y) 0
  have h₁ : IntegrableOn (fun _ => (1:ℝ)) T := integrableOn_const ((measure_mono ht).trans_lt
    (isCompact_closedBall _ _).measure_lt_top).ne
  have hi : IntegrableOn (fun y => 1-χ y) T := h₁.sub H.field.integrableOn
  apply le_trans (b := 16*r^2*(δ/16*r^2)) _ (le_of_eq (by ring))
  apply pair_integral (P := fun h => 0 ≤ dot n h) (J := J)
    hr₀ (by positivity) hS hT hs ht H.field.integrableOn hi ho
  intro h hh hp
  have hn : 0 ≤ h.1*U p+h.2*W p := by
    rw [hx,hy]
    change 0 ≤ dot n h at hp
    unfold dot at hp
    exact (mul_nonneg hk.le hp).trans_eq (by ring)
  refine ⟨pos_integrable H.field h,fun _ => le_max_right _ _,?_,hr h hh hn⟩
  filter_upwards [hu,(measurePreserving_add_right volume h).quasiMeasurePreserving.ae hu]
    with y h₁ h₂
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> simp [J,h₁,h₂]

/-- A scalar residual vanishing in the vacuum has zero average trace
when both frozen densities vanish and the vacuum share is bounded below. -/
theorem Slope.vacuum (H : Slope μ f U W) (hi : Integrable χ)
    (hu : ∀ᵐ x, χ x = 0 ∧ f x = 0 ∨ χ x = 1)
    (hv : ∀ᶠ r in 𝓝[>] (0:ℝ), r^2 ≤ ∫ y in closedBall p r, 1-χ y)
    (ha : Flat μ U p) (hb : Flat μ W p) (hx : U p = 0) (hy : W p = 0) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0:ℝ), (∫ y in closedBall p r, |f y|) ≤ δ*r^2 := by
  intro δ hd
  filter_upwards [H.two_sided ha hb hx hy (by positivity : 0 < δ/16),hv,self_mem_nhdsWithin]
    with r hr hv' hr'
  have hr₀ : 0 < r := hr'
  let S := closedBall p r
  let J := fun h y => |f (y+h)-f y|
  have h₁ : IntegrableOn (fun _ => (1:ℝ)) S :=
    integrableOn_const (isCompact_closedBall p r).measure_lt_top.ne
  have ht : IntegrableOn (fun y => 1-χ y) S := h₁.sub hi.integrableOn
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr₀)
  apply (mul_le_mul_of_nonneg_left hv' (integral_nonneg fun _ => abs_nonneg _)).trans
  apply le_trans (b := 16*r^2*(δ/16*r^2)) _ (le_of_eq (by ring))
  apply pair_integral (P := fun _ => True) (J := J)
    hr₀ (by positivity) measurableSet_closedBall measurableSet_closedBall
    Set.Subset.rfl Set.Subset.rfl H.field.abs.integrableOn ht (fun _ _ _ _ => trivial)
  intro h hh _
  refine ⟨((H.field.comp_add_right h).sub H.field).abs,fun _ => abs_nonneg _,?_,hr h hh⟩
  filter_upwards [hu] with y hy
  rcases hy with ⟨h₁,h₂⟩|h₁
  · simp [J,h₁,h₂]
  simp [J,h₁]
end Chain
end PlanarLJ.Cap.Push
