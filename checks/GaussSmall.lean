import GaussPair
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

def unitCost (B : Bulk ℝ) : ℝ := 12*(-2*eStar B)
def a₀ (B : Bulk ℝ) := Real.pi^6/(1440*B.b^6*B.z12)
def c₀ (B : Bulk ℝ) := Real.pi^3/(12*B.b^3*B.z6)
def smallAmp (B : Bulk ℝ) (u : ℝ) : ℂ := ↑(unitCost B*(a₀ B*u^5-c₀ B*u^2))
def smallZ (B : Bulk ℝ) (u : ℝ) : ℂ := ↑(u/B.b)
def smallMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance : SFinite smallMeasure := by unfold smallMeasure; infer_instance

def baseH (B : Bulk ℝ) := values smallMeasure (smallAmp B) (smallZ B)
def baseV (B : Bulk ℝ) := values smallMeasure (dualAmp B.b (smallAmp B) (smallZ B))
  (partner B.b ∘ smallZ B)

theorem small_pos : ∀ᵐ u ∂smallMeasure, u ∈ Set.Ioc (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

theorem small_sector {B : Bulk ℝ} (hb : B.correct) : Sector smallMeasure (smallZ B) := by
  refine ⟨1,?_⟩
  filter_upwards [small_pos] with u hu
  rw [smallZ,Complex.norm_of_nonneg (div_nonneg hu.1.le hb.1.le),Complex.ofReal_re,one_mul]

theorem small_admissible {B : Bulk ℝ} (hb : B.correct) :
    Admissible smallMeasure (smallAmp B) (smallZ B) := by
  have hc : Continuous (smallAmp B) := by unfold smallAmp; fun_prop
  refine ⟨hc.measurable,by unfold smallZ; fun_prop,?_,hc.integrableOn_Ioc,?_⟩
  · filter_upwards [small_pos] with u hu
    exact div_pos hu.1 hb.1
  have hi : Integrable (fun u => |B.b * unitCost B * (a₀ B*u^4 - c₀ B*u)|) smallMeasure :=
    Continuous.integrableOn_Ioc (by fun_prop)
  apply hi.congr
  filter_upwards [small_pos] with u hu
  have hp := hu.1
  have hb' := hb.1
  rw [smallAmp,Complex.norm_real,Real.norm_eq_abs,smallZ,Complex.ofReal_re,
    ← abs_of_pos (div_pos hp hb'),← abs_div]
  congr 1
  field_simp

/-- The polynomial Gaussian part, with the factor 12d₀ already included. -/
theorem small_pair {B : Bulk ℝ} (hb : B.correct) :
    TransformPair B.b (baseH B) (baseV B) :=
  (small_admissible hb).pair (small_sector hb) hb

end PlanarLJ.Spectral
