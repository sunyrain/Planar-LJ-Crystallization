import CapOptScale
import CapTravel
import CapCalSingle
import CapCalPhase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Optimum

open Smooth Knothe Body Slice Calibration
open scoped ContDiff
variable {E K : Set Pt} {τ a b s t r : ℝ} {T R L : Pt → Pt} {g w f : Pt → ℝ} {u v : Pt}

open Push.Chain
variable {B : Bulk ℝ} {S : Surface ℝ} {z : Pt → Pt} {μ : Measure Pt}
  {G : Gradient μ z} {I : Interface G}

/-- At equality one label suffices. Testing the occupation alone then
permits all maps into the corresponding rotated target. -/
theorem single_body [IsFiniteMeasure μ] (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hz : Continuum.Field B I) (ht : Trace.insideCost I = 0)
    (he : Trace.outsideCost S.c I = leading B Real.sqrt S) :
    ∃ (q : Pt) (E : Set Pt) (τ : ℝ),
      unit q ∧ (∀ᵐ x, z x = origin ∨ z x = q) ∧ volume.real E = B.b ∧
      (∀ᵐ x, solid z x = E.indicator (fun _ => (1:ℝ)) x) ∧
      Sharp E (rot (Trace.root q) '' {w | wulff S.c w}) τ := by
  obtain ⟨q,hq,hp⟩ := (Travel.supplies hb hs).phase hb hs hz ht he
  obtain ⟨E,hE,hv,hu⟩ := solid_source hb hz
  obtain ⟨τ,ht',ha,hl⟩ := source_scale hE hs
  have hr := Trace.root_unit q
  refine ⟨q,E,τ,hq,hp,hv,hu,hE,(hex_wulff hb hs).rotated hr,ht',?_,?_⟩
  · rw [rot_area hr,Body.area hs,ha]
  intro T g hm hk hg hw
  apply le_trans (hw.single hb hs hz hE hu hq hp hm hk hg)
  rw [hl,hv,he,leading]

end Optimum

end PlanarLJ.Cap
