import CapTravelCost
import CapCalSupply
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Travel
open Slice Body Real
variable {M x y u v s r t a b C d : ℝ} {K : Set Pt} {f g : ℝ → ℝ}

open Knothe Calibration

variable {B : Bulk ℝ} {S : Surface ℝ} {E : Set Pt} {F : Fan}

def transportFor (F : Fan) (E K : Set Pt) (q : Pt) (x : Pt) :=
  if q = origin then origin else F.field E (sectorDraw (moving K (angle q))) x

theorem active {q : Pt} (hq : unit q) (F : Fan) (E K : Set Pt) :
    transportFor F E K q = F.field E (sectorDraw (moving K (angle q))) := by
  have hn : q ≠ origin := by
    intro he
    simp [he,unit,norm2,dot,origin] at hq
  ext x <;> simp [transportFor,hn]

theorem transport_measurable (h : Hex K) (hf : F.Equal E) :
    Measurable (Function.uncurry (transportFor F E K)) := by
  have hh := hf.field_joint (D := fun t => sectorDraw (moving K t)) (paint_continuous h).measurable
  have hm : Measurable (fun p : Pt × Pt => (angle p.1,p.2)) :=
    (angle_measurable.comp measurable_fst).prodMk measurable_snd
  have hl : Measurable (fun p : Pt × Pt => F.field E (sectorDraw (moving K (angle p.1))) p.2) := by
    simpa only [Function.uncurry,Function.comp_def] using hh.comp hm
  change Measurable (fun p : Pt × Pt => if p.1 = origin then origin
    else F.field E (sectorDraw (moving K (angle p.1))) p.2)
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    measurable_const hl

/-- A common triangular transport for all orientations. Its price is
25M/212, obtained from the small-angle speed and the global oscillation. -/
theorem raw (hb : B.correct) (hs : S.correct B Real.sqrt) (hf : F.Equal E) :
    Raw S.c (25/212*radius S.c) (transportFor F E {x | wulff S.c x}) := by
  have h := wulff_shell hb hs
  refine ⟨mul_nonneg (by norm_num) h.pos.le,fun _ => if_pos rfl,transport_measurable h.body hf,
    ?_,?_⟩
  · intro q hq x
    rw [active hq]
    obtain ⟨p,hp,he⟩ := hf.moving_mem h.body (angle q) x
    rw [← he,spin_angle,Rim.axes_rot (Trace.root_unit _)]
    exact hp
  intro p q hp hq x
  rw [active hp,active hq]
  exact hf.lipschitz (fun _ hr ht => h.displacement hp hq hr ht) x

theorem supplies (hb : B.correct) (hs : S.correct B Real.sqrt) : Supplies S := by
  intro E hE τ ht he
  obtain ⟨F,hf⟩ := hE.fan
  refine ⟨_,_,margin (lt_trans (radius_cap hb hs) (by norm_num)),raw hb hs hf,?_⟩
  intro q hq w hw hn
  rw [active hq]
  exact (hf.moving_drives (hex_wulff hb hs) ht ((Body.area hs).trans he) (angle q)).lower hw hn

theorem comparison (hb : B.correct) (hs : S.correct B Real.sqrt) :
    Continuum.ComparisonLaw B S :=
  (supplies hb hs).comparison hb hs

end Travel

end PlanarLJ.Cap
