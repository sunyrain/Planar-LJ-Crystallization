import CapPushResidual
import CapFlatGrowth
import CapBlowTrace
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

open Metric
variable {μ : Measure Pt} {z : Pt → Pt} {p : Pt} {G : Gradient μ z}
  {I : Interface G} {K : Set Pt} {C : ℝ}

namespace Interface

structure AtPoint (I : Interface G) (p : Pt) : Prop where
  jump : I.Jump p
  no₀ : ¬ Pure (solid z) p 0
  no₁ : ¬ Pure (solid z) p 1
  first : Flat μ I.x.d p
  second : Flat μ I.y.d p
  ax : Flat μ G.a.d p
  bx : Flat μ G.b.d p
  cy : Flat μ G.c.d p
  dy : Flat μ G.d.d p

variable [IsFiniteMeasure μ]

theorem ae_flat (I : Interface G) (hi : Bounded (solid z)) {g : Pt → ℝ}
    (hg : Integrable g μ) : ∀ᵐ x ∂I.perimeter, Flat μ g x := by
  filter_upwards [I.jump,I.ae (I.x.ae_flat hi.unit hg),I.ae (I.y.ae_flat hi.unit hg)]
    with x hx hu hv
  exact hx.active.elim hu hv

theorem atPoint (I : Interface G) (hi : Bounded (solid z)) :
    ∀ᵐ p ∂I.perimeter, I.AtPoint p := by
  filter_upwards [I.jump,I.no_pure hi (by norm_num : (0:ℝ) ≠ 1/2),
    I.no_pure hi (by norm_num : (1:ℝ) ≠ 1/2),I.ae_flat hi I.x.integrable,
    I.ae_flat hi I.y.integrable,I.ae_flat hi G.a.integrable,I.ae_flat hi G.b.integrable,
    I.ae_flat hi G.c.integrable,I.ae_flat hi G.d.integrable]
    with x hj h₀ h₁ hx hy ha hb hc hd
  exact ⟨hj,h₀,h₁,hx,hy,ha,hb,hc,hd⟩

theorem slope (I : Interface G) (hi : Integrable (solid z)) :
    Slope μ (solid z) I.x.d I.y.d :=
  ⟨hi,I.x.integrable,I.y.integrable,I.x.action,I.y.action⟩

theorem AtPoint.mixed (h : I.AtPoint p) (H : Profile K C z) (hi : Integrable (solid z)) :
    Mixed (solid z) p (I.normal p) :=
  (I.slope hi).mixed (solid_range H) h.first h.second h.jump.size h.jump.first h.jump.second

theorem AtPoint.phase (h : I.AtPoint p) (H : Profile K C z) (hz : Integrable z)
    (hi : Integrable (solid z)) : PurePhase z p (I.phase p) := by
  have hv := vacuum_share hi (solid_range H) h.jump.normal (h.mixed H hi) h.no₀ h.no₁
  have hf : Slope μ (Prod.fst ∘ z) G.a.d G.c.d :=
    ⟨hz.fst,G.a.integrable,G.c.integrable,G.a.action,G.c.action⟩
  have hg : Slope μ (Prod.snd ∘ z) G.b.d G.d.d :=
    ⟨hz.snd,G.b.integrable,G.d.integrable,G.b.action,G.d.action⟩
  have hx : ∀ᵐ x, solid z x = 0 ∧ (Prod.fst ∘ z) x = 0 ∨ solid z x = 1 := by
    filter_upwards [H.values] with x hx
    rcases hx.1 with h|h
    · simp [solid,h,origin,norm2,dot]
    exact Or.inr h
  have hy : ∀ᵐ x, solid z x = 0 ∧ (Prod.snd ∘ z) x = 0 ∨ solid z x = 1 := by
    filter_upwards [H.values] with x hx
    rcases hx.1 with h|h
    · simp [solid,h,origin,norm2,dot]
    exact Or.inr h
  have hr := hf.component (I.slope hi) hx hv h.ax h.cy h.first h.second h.jump.ax h.jump.cy
  have hs := hg.component (I.slope hi) hy hv h.bx h.dy h.first h.second h.jump.bx h.jump.dy
  intro δ hd
  filter_upwards [hr _ (half_pos hd),hs _ (half_pos hd)] with r ht hu
  let a := I.phase p
  have h₁ : Integrable (fun x => |(Prod.fst ∘ z) x - solid z x*a.1|) :=
    (hz.fst.sub (hi.mul_const a.1)).abs
  have h₂ : Integrable (fun x => |(Prod.snd ∘ z) x - solid z x*a.2|) :=
    (hz.snd.sub (hi.mul_const a.2)).abs
  apply le_trans _ ((add_le_add ht hu).trans_eq (show δ/2*r^2+δ/2*r^2 = δ*r^2 by ring))
  rw [← integral_add h₁.integrableOn h₂.integrableOn]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => dist_nonneg)
    (h₁.add h₂).integrableOn
  filter_upwards with x
  rw [dist_eq_norm,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

/-- The characteristic function and both tag coordinates have one common
oriented jump at perimeter almost every point, at every sufficiently
small scale, in the measurable frame selected by the phase. -/
theorem viewing_trace (I : Interface G) (H : Profile K C z) (hz : Integrable z) :
    ∀ᵐ p ∂I.perimeter, ∀ hn : unit (I.normal p),
      (Trace.viewing p (I.phase p) (I.normal p) hn).Trace z := by
  have hi := (bounded_parts H hz).2.2
  filter_upwards [I.atPoint hi] with x hx hn
  exact Chain.viewing_trace hz (H.values.mono fun _ h => h.1) hn hx.jump.phase
    (hx.mixed H hi.integrable) hx.no₀ hx.no₁ (hx.phase H hz hi.integrable)

theorem trace (I : Interface G) (H : Profile K C z) (hz : Integrable z) :
    ∀ᵐ p ∂I.perimeter, ∃ V : Rim.View,
      V.p = p ∧ sixth V.e = I.phase p ∧ rot V.e V.ν = I.normal p ∧ V.Trace z := by
  filter_upwards [I.jump,I.viewing_trace H hz] with p hp ht
  exact ⟨Trace.viewing p (I.phase p) (I.normal p) hp.normal,rfl,Trace.sixth_root hp.phase,
    Trace.viewing_normal p (I.phase p) hp.normal,ht hp.normal⟩

end Interface
end Chain
end PlanarLJ.Cap.Push
