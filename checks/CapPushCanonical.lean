import CapPushNorm
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

variable {μ V W : Measure Pt} [IsFiniteMeasure μ] [IsFiniteMeasure V] [IsFiniteMeasure W]
  {z : Pt → Pt} {p q : Pt → ℂ}

private def shift (V μ : Measure Pt) (p : Pt → ℂ) (x : Pt) :=
  (V.rnDeriv μ x).toReal • p x

private theorem shift_pair (ha : V ≪ μ) (F p : Pt → ℂ) :
    (∫ x, testPair (F x) (shift V μ p x) ∂μ) = ∫ x, testPair (F x) (p x) ∂V := by
  refine Eq.trans ?_ (integral_rnDeriv_smul (f := fun x => testPair (F x) (p x)) ha)
  apply integral_congr_ae
  filter_upwards with x
  rw [shift,Complex.real_smul,testPair,testPair,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    smul_eq_mul]
  ring

private theorem shift_size (ha : V ≪ μ) (hp : Polar V p) {S : Set Pt} (hs : MeasurableSet S) :
    (∫ x in S, ‖shift V μ p x‖ ∂μ) = V.real S := by
  simp only [shift,norm_smul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have ht := setIntegral_rnDeriv_smul (f := fun x => ‖p x‖) ha hs
  simp only [smul_eq_mul] at ht
  rw [ht,integral_congr_ae (ae_restrict_of_ae (show (fun x => ‖p x‖) =ᵐ[V] fun _ => (1:ℝ)
    from hp.unit)),setIntegral_const,smul_eq_mul,mul_one]

omit [IsFiniteMeasure μ] in
private theorem equal_pair {u w : Pt → ℂ} (hu : Integrable u μ) (hw : Integrable w μ)
    (he : ∀ F : Pt → ℂ, ContDiff ℝ ∞ F → HasCompactSupport F →
      (∫ x, testPair (F x) (u x) ∂μ) = ∫ x, testPair (F x) (w x) ∂μ) :
    u =ᵐ[μ] w := by
  have h₁ : (fun x => (u x).re) =ᵐ[μ] fun x => (w x).re := by
    apply eq_of_tests hu.re hw.re
    intro φ hφ
    have hx := he _ (Complex.ofRealCLM.contDiff.comp hφ.smooth)
      (hφ.cpt.comp_left (map_zero Complex.ofRealCLM))
    simpa [testPair] using hx
  have h₂ : (fun x => (u x).im) =ᵐ[μ] fun x => (w x).im := by
    apply eq_of_tests hu.im hw.im
    intro φ hφ
    have hq : HasCompactSupport (Complex.ofRealCLM ∘ φ) :=
      hφ.cpt.comp_left (map_zero Complex.ofRealCLM)
    have hx := he _ ((Complex.ofRealCLM.contDiff.comp hφ.smooth).mul
      (contDiff_const (c := Complex.I))) hq.mul_right
    simpa [testPair] using hx
  filter_upwards [h₁,h₂] with x hx hy
  exact Complex.ext hx hy

theorem identify_mass (hV : V ≪ μ) (hW : W ≪ μ) (hp : Polar V p) (hq : Polar W q)
    (hv : IsCurl z V p) (hw : IsCurl z W q) : V = W := by
  have hi : Integrable (shift V μ p) μ := (integrable_rnDeriv_smul_iff hV).mpr hp.integrable
  have hj : Integrable (shift W μ q) μ := (integrable_rnDeriv_smul_iff hW).mpr hq.integrable
  have he : shift V μ p =ᵐ[μ] shift W μ q := by
    apply equal_pair hi hj
    intro F hf hk
    rw [shift_pair hV,shift_pair hW,← hv F hf hk,hw F hf hk]
  apply Measure.ext
  intro S hs
  rw [← ENNReal.ofReal_toReal (measure_ne_top V S),← ENNReal.ofReal_toReal (measure_ne_top W S)]
  congr 1
  change V.real S = W.real S
  rw [← shift_size hV hp hs,← shift_size hW hq hs]
  exact integral_congr_ae (ae_restrict_of_ae (he.mono (fun _ hx => congrArg norm hx)))

end Chain

variable {V W : Measure Pt} [IsFiniteMeasure V] [IsFiniteMeasure W]
  {z : Pt → Pt} {p q : Pt → ℂ} {K : Set Pt} {C : ℝ}

/-- Polar measures representing the same circulation coincide. -/
theorem IsCurl.unique (hv : IsCurl z V p) (hp : Polar V p) (hw : IsCurl z W q) (hq : Polar W q) :
    V = W :=
  Chain.identify_mass (μ := V+W) (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
    (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)) hp hq hv hw

/-- The same measure priced in the discrete lower bound is the full
variation of the BV limit, on every measurable set. -/
theorem IsCurl.variation (hv : IsCurl z V p) (hp : Polar V p)
    (hs : Profile K C z) (hz : Integrable z) : Chain.VariationMeasure z V := by
  obtain ⟨μ,hμ,⟨G⟩⟩ := Chain.gradient hs hz
  obtain ⟨hW,q,hq,hw⟩ := G.polar hs hz
  exact ⟨μ,hμ,G,hv.unique hp hw hq⟩

theorem IsCurl.variation_eq (hv : IsCurl z V p) (hp : Polar V p)
    (hs : Profile K C z) (hz : Integrable z) {μ : Measure Pt} [IsFiniteMeasure μ]
    (G : Chain.Gradient μ z) : V = G.variation := by
  obtain ⟨hW,q,hq,hw⟩ := G.polar hs hz
  exact hv.unique hp hw hq

end PlanarLJ.Cap.Push
