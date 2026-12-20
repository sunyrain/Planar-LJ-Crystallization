import CapPushGradient
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

/-- Distributional curl in the convention of curlDual. -/
def Gradient.curl {μ : Measure Pt} {z : Pt → Pt} (G : Gradient μ z) (x : Pt) :=
  ((G.c.d x - G.b.d x : ℝ) : ℂ) + ((G.a.d x + G.d.d x : ℝ) : ℂ) * Complex.I

/-- Frobenius norm of the density of the matrix derivative. -/
def Gradient.size {μ : Measure Pt} {z : Pt → Pt} (G : Gradient μ z) (x : Pt) :=
  √((G.a.d x)^2 + (G.b.d x)^2 + (G.c.d x)^2 + (G.d.d x)^2)

def Gradient.variation {μ : Measure Pt} {z : Pt → Pt} (G : Gradient μ z) :=
  μ.withDensity (fun x => ENNReal.ofReal (G.size x))

def VariationMeasure (z : Pt → Pt) (V : Measure Pt) : Prop :=
  ∃ μ : Measure Pt, IsFiniteMeasure μ ∧ ∃ G : Gradient μ z, V = G.variation

variable {μ : Measure Pt} {z : Pt → Pt} {C : ℝ} {K : Set Pt}

theorem Gradient.curl_measurable (G : Gradient μ z) : Measurable G.curl :=
  (G.c.measurable.sub G.b.measurable).complex_ofReal.add
    ((G.a.measurable.add G.d.measurable).complex_ofReal.mul measurable_const)

theorem Gradient.curl_integrable [IsFiniteMeasure μ] (G : Gradient μ z) : Integrable G.curl μ :=
  (G.c.integrable.sub G.b.integrable).ofReal.add
    ((G.a.integrable.add G.d.integrable).ofReal.mul_const Complex.I)

theorem Gradient.norm_eq [IsFiniteMeasure μ] (G : Gradient μ z)
    (H : Profile K C z) (hz : Integrable z) : ∀ᵐ x ∂μ, ‖G.curl x‖ = G.size x := by
  filter_upwards [G.rank H hz] with x hx
  rw [size,← Real.sqrt_sq (norm_nonneg (G.curl x)),← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,curl]
  congr 1
  simp
  linear_combination 2*hx

/-- The Frobenius variation is exactly the mass of the complex curl,
including on any singular part of the derivative. -/
theorem Gradient.variation_eq [IsFiniteMeasure μ] (G : Gradient μ z)
    (H : Profile K C z) (hz : Integrable z) :
    G.variation = Riesz.total μ G.curl := by
  apply withDensity_congr_ae
  filter_upwards [G.norm_eq H hz] with x hx
  rw [hx]

private theorem pairable [IsFiniteMeasure μ] {v : Pt} {f φ : Pt → ℝ}
    (e : Entry μ v f) (h : Test φ) : Integrable (fun x => φ x * e.d x) μ :=
  e.integrable.bdd_mul h.smooth.continuous.aestronglyMeasurable
    (h.cpt.exists_bound_of_continuous h.smooth.continuous)

theorem Gradient.curl_test [IsFiniteMeasure μ] (G : Gradient μ z) {F : Pt → ℂ}
    (hf : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) :
    curlDual z F = ∫ x, testPair (F x) (G.curl x) ∂μ := by
  obtain ⟨hu,hv⟩ := components hf hk
  unfold curlDual dual
  erw [G.c.action _ hu,G.a.action _ hv,G.d.action _ hv,G.b.action _ hu,
    ← integral_add (pairable G.c hu) (pairable G.a hv),
    ← integral_add ((pairable G.c hu).add (pairable G.a hv)) (pairable G.d hv),
    ← integral_sub (((pairable G.c hu).add (pairable G.a hv)).add (pairable G.d hv))
      (pairable G.b hu)]
  apply integral_congr_ae
  filter_upwards with x
  simp [testPair,curl]
  ring

theorem Gradient.polar [IsFiniteMeasure μ] (G : Gradient μ z)
    (H : Profile K C z) (hz : Integrable z) :
    IsFiniteMeasure G.variation ∧
      ∃ p : Pt → ℂ, Polar G.variation p ∧ IsCurl z G.variation p := by
  rw [G.variation_eq H hz]
  obtain ⟨hV,hp,he⟩ := Riesz.normalize G.curl_measurable G.curl_integrable
  exact ⟨hV,_,hp,fun F hc hk => (G.curl_test hc hk).trans (he F)⟩

end Chain
end PlanarLJ.Cap.Push
