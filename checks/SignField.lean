import SignConsequences
import CapField
import CapPushInside
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

open Continuum Push.Chain Smooth Trace

/-- No comparison kernel, polygonal recovery, or profile construction
is assumed. A single limit works simultaneously for every cell law. -/
theorem ground_field {B : Bulk ℝ} {F : ℕ → ℝ} {X : ℕ → Config ℝ} {h : ℕ → ℕ} {e : ℝ}
    (hb : B.correct) (hf : ∀ n, minimum B n (F n))
    (hx : GroundSequence B F X) (hi : Increasing h)
    (he : limit (fun j => excess B Real.sqrt F (h j)) e) :
    ∃ (u : ℕ → ℕ) (p : ℕ → Pt) (z : Pt → Pt) (μ : Measure Pt) (G : Gradient μ z) (I : Interface G),
      IsFiniteMeasure μ ∧ StrictMono u ∧
      Converges (fun j => label Real.sqrt (h (u j)) (p j) (X (h (u j)))) z ∧ Continuum.Field B I ∧
      9/52 * G.variation.real Set.univ ≤ e ∧
      MeasurableSet (densityOne z) ∧ insideCost I = G.variation.real (densityOne z) ∧
      ∀ S : Surface ℝ, S.correct B Real.sqrt →
        outsideCost S.c I + 9/52 * G.variation.real (densityOne z) ≤ e := by
  obtain ⟨u,p,z,μ,G,I,hμ,hu,hc,hd,ht,hl⟩ :=
    original hb (exact_margin hb) hf hx hi he
  obtain ⟨_,_,_,h₀⟩ := hd.bounded
  have hr := I.real_inside h₀ hd.integrable
  refine ⟨u,p,z,μ,G,I,hμ,hu,hc,hd,ht,densityOne_measurable h₀ hd.integrable,hr,?_⟩
  intro S hs
  rw [← hr]
  exact hl S hs

/-- Both remaining statements concern a single continuum field at a
time. The constants and the interface are fixed by that field. -/
theorem selection_via_continuum
    (h : ∀ (B : Bulk ℝ) (S : Surface ℝ), B.correct → S.correct B Real.sqrt →
      ComparisonLaw B S ∧ EqualityLaw B S) : RealTarget :=
  selection_via_layers fun _ hb _ hs =>
    layers hb hs (exact_margin hb) (h _ _ hb hs).1 (h _ _ hb hs).2

end Interpolation

end PlanarLJ.Spectral
