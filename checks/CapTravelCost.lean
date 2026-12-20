import CapTravelPrice
import CapTravelDraw
import CapSliceDeriv
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Travel
open Slice Body Real
variable {M x y u v s r t a b C d : ℝ} {K : Set Pt} {f g : ℝ → ℝ}

open Knothe

theorem Shell.track (h : Shell K M) (hs : s ∈ Set.Ioo (0:ℝ) 1) : Track K s M := by
  refine ⟨h.body,hs,h.pos,?_,h.body.continuous_X s,h.body.continuous_Y s,
    h.body.deriv_Y hs⟩
  intro t
  simpa only [norm2,dot,← sq] using (h.turn t).outside _ (h.body.point_mem s t).1

theorem Shell.close (h : Shell K M)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) (u v : ℝ) :
    norm2 (sectorDraw (moving K v) (r,s) - sectorDraw (moving K u) (r,s)) ≤ (16/27*M*|v-u|)^2 := by
  have hd (t : ℝ) : Continuous (fun z : ℝ => sectorDraw (moving K t) (r,z)) := by
    have hp := paint_continuous h.body
    have hw : Continuous (fun z : ℝ => (t,(r,z))) := by fun_prop
    simpa only [Function.comp_def] using hp.comp hw
  have hn : Continuous (fun z : ℝ =>
      norm2 (sectorDraw (moving K v) (r,z) - sectorDraw (moving K u) (r,z))) := by
    have ho : Continuous (fun p : Pt => norm2 p) := by unfold norm2 dot; fun_prop
    simpa only [Function.comp_def] using ho.comp ((hd v).sub (hd u))
  have hz := isClosed_le hn (continuous_const (y := (16/27*M*|v-u|)^2))
  have hl := closure_minimal (s := Set.Ioo (0:ℝ) 1)
    (fun i hi => (h.track hi).close hr u v) hz
  rw [closure_Ioo zero_ne_one] at hl
  exact hl hs

theorem Shell.displacement (h : Shell K M)
    {p q z : Pt} (hp : unit p) (hq : unit q)
    (hr : z.1 ∈ Set.Icc (0:ℝ) 1) (hs : z.2 ∈ Set.Icc (0:ℝ) 1) :
    √(norm2 (sectorDraw (moving K (angle p)) z - sectorDraw (moving K (angle q)) z)) ≤
      25/212*M * √(norm2 (p-q)) := by
  obtain ⟨v,u,hv,hu,hv',hu',ht⟩ := short_angles h.body hp hq
  rw [← hv,← hu]
  have hm := h.pos
  have hl := price hm ht
    (sqrt_le_iff.mpr ⟨by positivity,h.close hr hs u v⟩)
    (sqrt_le_iff.mpr ⟨by positivity,h.far hr hs u v⟩)
  rw [hv',hu'] at hl
  exact hl

end Travel

end PlanarLJ.Cap
