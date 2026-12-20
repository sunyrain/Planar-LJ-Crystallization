import GaussBasis
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

theorem baseH_eq (B : Bulk ℝ) (s : ℝ) :
    baseH B s = ∫ u, unitCost B * (a₀ B*u^5-c₀ B*u^2) *
      Real.exp (-Real.pi*u*s/B.b) ∂smallMeasure := by
  unfold baseH values mix
  have he (u : ℝ) : smallAmp B u * atom (smallZ B u) s =
      Complex.ofReal (unitCost B * (a₀ B*u^5-c₀ B*u^2) * Real.exp (-Real.pi*u*s/B.b)) := by
    rw [Complex.ofReal_mul,Complex.ofReal_exp,smallAmp,atom,smallZ]
    congr 2
    push_cast
    ring
  simp_rw [he,integral_complex_ofReal,Complex.ofReal_re]

theorem baseV_eq {B : Bulk ℝ} (hb : B.correct) (s : ℝ) :
    baseV B s = ∫ u, unitCost B * (a₀ B*u^5-c₀ B*u^2)/u *
      Real.exp (-Real.pi*s/(B.b*u)) ∂smallMeasure := by
  unfold baseV values mix
  have hn : (B.b:ℂ) ≠ 0 := by exact_mod_cast hb.1.ne'
  have he (u : ℝ) : dualAmp B.b (smallAmp B) (smallZ B) u *
      atom ((partner B.b ∘ smallZ B) u) s =
      Complex.ofReal (unitCost B * (a₀ B*u^5-c₀ B*u^2)/u *
        Real.exp (-Real.pi*s/(B.b*u))) := by
    rw [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_exp,dualAmp,smallAmp,atom,
      Function.comp_apply,partner,smallZ]
    rw [Complex.ofReal_div, mul_div_cancel₀ _ hn]
    congr 2
    push_cast
    by_cases hu : u = 0
    · simp [hu]
    have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu
    field_simp
  simp_rw [he,integral_complex_ofReal,Complex.ofReal_re]

def Segment.dualTerm (L : Segment) (b s : ℝ) :=
  ∫ u, L.amp u / (b * (L.k - Complex.I * L.y u)) *
    atom (partner b (L.k - Complex.I * L.y u)) s ∂smallMeasure

theorem Coefficients.transformed (W : Coefficients) {b s : ℝ} (hb : 0 < b) (hs : 0 ≤ s) :
    Summable (fun p => (W.pieces p).dualTerm b s) ∧
    W.frequencies.V b s = (∑' p, (W.pieces p).dualTerm b s).re := by
  let f := fun p : (ℕ × Mode) × ℝ =>
    (W.pieces p.1).amp p.2 / (b * ((W.pieces p.1).k - Complex.I * (W.pieces p.1).y p.2)) *
    atom (partner b ((W.pieces p.1).k - Complex.I * (W.pieces p.1).y p.2)) s
  have hi : Integrable f (Measure.count.prod smallMeasure) :=
    (W.frequencies.admissible.dual W.frequencies.sector hb).at_s hs
  refine ⟨(integrable_count_iff.mp hi.integral_prod_left).of_norm,?_⟩
  change (∫ p, f p ∂Measure.count.prod smallMeasure).re = _
  rw [integral_prod f hi,integral_countable' hi.integral_prod_left]
  simp [Measure.real,Segment.dualTerm,f]

end PlanarLJ.Spectral
