import CapTraceRegular
import CapFieldLimit
import CapAlign
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Continuum

open Push.Chain Smooth Trace

variable {B : Bulk ℝ} {S : Surface ℝ} {J : KernelData B} {h : ℕ → ℕ} {Y : ℕ → Layer}
  {e : ℝ} {z : Pt → Pt} {μ : Measure Pt} {G : Gradient μ z} {I : Interface G} {K : Set Pt} {C : ℝ}

/-- Continuum data, independent of particle sequences or kernels. -/
structure Field (B : Bulk ℝ) (I : Interface G) : Prop where
  integrable : Integrable z
  bounded : ∃ K C, IsCompact K ∧ Smooth.Profile K C z
  volume : volumeOf z = B.b

theorem Field.finite [IsFiniteMeasure μ] (hf : Field B I) : IsFiniteMeasure G.variation := by
  obtain ⟨_,_,_,hs⟩ := hf.bounded
  exact (G.polar hs hf.integrable).1

theorem Field.regular [IsFiniteMeasure μ] (hf : Field B I) : Regular I := by
  obtain ⟨_,_,_,hs⟩ := hf.bounded
  exact Trace.regular I hs hf.integrable

/-- Only a strict gap to the atomistic variation cost is needed. -/
def ComparisonLaw (B : Bulk ℝ) (S : Surface ℝ) :=
  ∀ {μ : Measure Pt} [IsFiniteMeasure μ] {z : Pt → Pt} {G : Gradient μ z} {I : Interface G},
    Field B I → ∃ κ : ℝ, κ < 9/52 ∧
      leading B Real.sqrt S ≤ outsideCost S.c I + κ * insideCost I

def EqualityLaw (B : Bulk ℝ) (S : Surface ℝ) :=
  ∀ {μ : Measure Pt} [IsFiniteMeasure μ] {z : Pt → Pt} {G : Gradient μ z} {I : Interface G},
    Field B I → insideCost I = 0 → outsideCost S.c I = leading B Real.sqrt S →
      ∃ p u, unit u ∧ Single B S z p u

theorem ComparisonLaw.exact [IsFiniteMeasure μ] (h : ComparisonLaw B S) (hf : Field B I)
    (hl : outsideCost S.c I + 9/52 * insideCost I ≤ e)
    (hu : e ≤ leading B Real.sqrt S) :
    insideCost I = 0 ∧ outsideCost S.c I = leading B Real.sqrt S ∧
      e = leading B Real.sqrt S := by
  obtain ⟨κ,hκ,hb⟩ := h hf
  have ht : insideCost I = 0 := by
    have h₀ : 0 ≤ insideCost I := measureReal_nonneg
    by_contra he
    have hp := mul_lt_mul_of_pos_right hκ (lt_of_le_of_ne h₀ (Ne.symm he))
    linarith only [hl,hb,hu,hp]
  rw [ht,mul_zero,add_zero] at hl hb
  exact ⟨ht,le_antisymm (hl.trans hu) hb,le_antisymm hu (hb.trans hl)⟩

theorem Field.boundary [IsFiniteMeasure μ] (hf : Field B I) (hy : Confined B h Y e) (hb : B.correct)
    (hm : Margin J) (hs : S.correct B Real.sqrt) (hc : Converges (tags h Y) z) :
    Boundary B S.c Y I.rimᶜ (outsideCost S.c I) := by
  haveI := hf.finite
  haveI : IsFiniteMeasure I.perimeter := by unfold Interface.perimeter; infer_instance
  exact hf.regular.boundary hy hb hm hs.1 hc

theorem Field.lower [IsFiniteMeasure μ] (hf : Field B I) (hy : Confined B h Y e) (hb : B.correct)
    (hm : Margin J) (hs : S.correct B Real.sqrt) (hc : Converges (tags h Y) z)
    {p : Pt → ℂ} (hp : Push.Polar G.variation p) (hv : Push.IsCurl z G.variation p) :
    outsideCost S.c I + 9/52 * insideCost I ≤ e := by
  haveI := hf.finite
  exact hy.localized hb hm hc hp hv hs.1 I.rim_meas.compl (hf.boundary hy hb hm hs hc)

end Continuum

end PlanarLJ.Cap
