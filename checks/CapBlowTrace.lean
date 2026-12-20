import CapBlow
import CapTraceFrame
import CapSquareTest
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push.Chain
open Smooth

variable {z : Pt → Pt} {a n p : Pt}

private theorem unit_bound (ha : unit a) : ‖a‖ ≤ 1 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  unfold unit norm2 dot at ha
  exact max_le (by apply abs_le.mpr; constructor <;> nlinarith)
    (by apply abs_le.mpr; constructor <;> nlinarith)

private theorem occupation (hi : Integrable z)
    (hu : ∀ᵐ x, z x = origin ∨ unit (z x)) :
    Integrable (solid z) ∧ ∀ᵐ x, solid z x = 0 ∨ solid z x = 1 := by
  have hb : ∀ᵐ x, ‖z x‖ ≤ 1 := by
    filter_upwards [hu] with x hx
    rcases hx with hx|hx
    · rw [hx,show origin = (0 : Pt) from rfl,norm_zero]; exact zero_le_one
    exact unit_bound hx
  have hf : Bounded (Prod.fst ∘ z) := ⟨hi.fst,hb.mono (fun x hx => by
    rw [Function.comp_apply,← Real.norm_eq_abs]; exact (norm_fst_le (z x)).trans hx)⟩
  have hg : Bounded (Prod.snd ∘ z) := ⟨hi.snd,hb.mono (fun x hx => by
    rw [Function.comp_apply,← Real.norm_eq_abs]; exact (norm_snd_le (z x)).trans hx)⟩
  refine ⟨(hf.mul hf).integrable.add (hg.mul hg).integrable,?_⟩
  filter_upwards [hu] with x hx
  rcases hx with hx|hx
  · exact Or.inl (by simp [solid,hx,norm2,dot,origin])
  exact Or.inr hx

private theorem model_as_scale (ha : unit a) (hn : unit n) (p x : Pt) :
    (Trace.viewing p a n hn).model x =
      (if dot n (x-p) < 0 then (1:ℝ) else 0) • a := by
  rw [Rim.View.model,Square.image_eq,Square.normal,Trace.viewing_normal]
  have he : sixth (Trace.viewing p a n hn).e = a := Trace.sixth_root ha
  rw [he]
  have hx : (Rim.axes n (x-(Trace.viewing p a n hn).p)).1 = dot n (x-p) := by
    simp [Rim.axes,dot,Trace.viewing]
    ring
  rw [hx]
  split <;> simp only [one_smul,zero_smul]
  rfl

private theorem loss_bound (hi : Integrable z) (hs : Integrable (solid z))
    (ha : unit a) (hn : unit n) (p : Pt) (r : ℝ) :
    (Trace.viewing p a n hn).loss z r ≤
      (∫ x in Metric.closedBall p (8*r), dist (z x) (scale (solid z x) a)) +
      (∫ x in Metric.closedBall p (8*r),
        |solid z x - (if dot n (x-p) < 0 then 1 else 0)|) := by
  have h₁ : Integrable (fun x => dist (z x) (scale (solid z x) a)) := by
    simp only [dist_eq_norm]
    exact (hi.sub (hs.smul_const a)).norm
  let T : Set Pt := {x | dot n (x-p) < 0}
  have hT : MeasurableSet T := by
    refine (isOpen_lt ?_ continuous_const).measurableSet
    unfold dot
    fun_prop
  have h₂ : IntegrableOn (fun x => |solid z x - (if dot n (x-p) < 0 then 1 else 0)|)
      (Metric.closedBall p (8*r)) := by
    have h := hs.integrableOn.sub ((Blow.const_on p (8*r)).indicator hT)
    simpa only [Set.indicator,T,Set.mem_setOf_eq] using h.abs
  rw [← integral_add h₁.integrableOn h₂]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => dist_nonneg)
    (h₁.integrableOn.add h₂)
  apply Eventually.of_forall
  intro x
  apply (dist_triangle (z x) (scale (solid z x) a) _).trans
  apply add_le_add le_rfl
  rw [model_as_scale ha hn,dist_eq_norm]
  change ‖solid z x • a - (if dot n (x-p) < 0 then (1:ℝ) else 0) • a‖ ≤ _
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (unit_bound ha)

/-- At a nonpure ordered point the phase estimate and occupation
estimate together give the full half-space trace, in the canonical
measurable frame. The factor 8 is the one in the definition of loss. -/
theorem viewing_trace (hi : Integrable z) (hu : ∀ᵐ x, z x = origin ∨ unit (z x))
    (hn : unit n) (ha : unit a) (hm : Mixed (solid z) p n)
    (h₀ : ¬ Pure (solid z) p 0) (h₁ : ¬ Pure (solid z) p 1)
    (hphase : PurePhase z p a) :
    (Trace.viewing p a n hn).Trace z := by
  obtain ⟨hs,hv⟩ := occupation hi hu
  intro δ hδ
  have hz := Trace.zoom (show (0:ℝ) < 8 by norm_num)
  filter_upwards [hz.eventually (hphase (δ/128) (by positivity)),
    hz.eventually (half_space hs hv hn hm h₀ h₁ (δ/128) (by positivity))]
      with r hr hr'
  exact (loss_bound hi hs ha hn p r).trans
    ((add_le_add hr hr').trans (le_of_eq (by ring)))

theorem trace_of_mixed (hi : Integrable z) (hu : ∀ᵐ x, z x = origin ∨ unit (z x))
    (hn : unit n) (ha : unit a) (hm : Mixed (solid z) p n)
    (h₀ : ¬ Pure (solid z) p 0) (h₁ : ¬ Pure (solid z) p 1)
    (hphase : PurePhase z p a) :
    ∃ V : Rim.View, V.p = p ∧ sixth V.e = a ∧ rot V.e V.ν = n ∧ V.Trace z :=
  ⟨Trace.viewing p a n hn,rfl,Trace.sixth_root ha,Trace.viewing_normal p a hn,
    viewing_trace hi hu hn ha hm h₀ h₁ hphase⟩

end PlanarLJ.Cap.Push.Chain
