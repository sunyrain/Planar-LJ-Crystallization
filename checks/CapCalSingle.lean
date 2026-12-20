import CapCalWall
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

variable {μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {I : Interface G}
  {B : Bulk ℝ} {S : Surface ℝ} {q : Pt} {T : Pt → Pt} {g : Pt → ℝ} {E : Set Pt}

theorem rotated_bound (hb : B.correct) (hs : S.correct B Real.sqrt) (hm : Measurable T)
    (hk : ∀ x, T x ∈ rot (Trace.root q) '' {y | wulff S.c y}) :
    BoundedMap T 2 ∧ ∀ x, wulff S.c (Rim.axes (Trace.root q) (T x)) := by
  have hu := Trace.root_unit q
  constructor
  · refine ⟨hm,fun x => ?_⟩
    obtain ⟨y,hy,he⟩ := hk x
    have hd : norm2 (rot (Trace.root q) y) = norm2 y := by
      simpa only [d2,csub,origin,rot,norm2,dot,mul_zero,zero_mul,sub_zero,
        add_zero] using Rim.rot_d2 hu y origin
    apply (norm_le_euclidean _).trans
    rw [← he,hd]
    exact (wulff_cap hb hs.1 hy).le.trans (by norm_num)
  intro x
  obtain ⟨y,hy,he⟩ := hk x
  rw [← he,Rim.axes_rot hu]
  exact hy

theorem Weak.single_solid [IsFiniteMeasure μ] (hw : Weak T g)
    (hb : B.correct) (hs : S.correct B Real.sqrt) (hz : Continuum.Field B I)
    (hq : unit q) (hp : ∀ᵐ x, z x = origin ∨ z x = q)
    (hm : Measurable T) (hk : ∀ x, T x ∈ rot (Trace.root q) '' {y | wulff S.c y})
    (hg : Integrable g) :
    (∫ x, solid z x * g x) ≤ Trace.outsideCost S.c I := by
  obtain ⟨hT,hk'⟩ := rotated_bound hb hs hm hk
  obtain ⟨_,_,_,hz'⟩ := hz.bounded
  have hi := (bounded_parts hz' hz.integrable).2.2
  apply le_of_tendsto' (average_test_limit hi hg)
  intro n
  obtain ⟨h₁,h₂⟩ := wall_test hb hs hz hq hp (hT.smooth n) (hT.body hk' n)
  apply le_trans _ h₂
  apply integral_mono_ae (weighted_average_int hi hg n) h₁
  filter_upwards with x
  exact mul_le_mul_of_nonneg_left (hw.average hT n x) (Rim.norm_pos _)

/-- Equalities in the single-label problem can be tested against any
bounded transport, retaining its full integrable divergence defect. -/
theorem Weak.single [IsFiniteMeasure μ] (hw : Weak T g)
    (hb : B.correct) (hs : S.correct B Real.sqrt) (hz : Continuum.Field B I)
    (hE : Knothe.Source E) (he : ∀ᵐ x, solid z x = E.indicator (fun _ => (1:ℝ)) x)
    (hq : unit q) (hp : ∀ᵐ x, z x = origin ∨ z x = q)
    (hm : Measurable T) (hk : ∀ x, T x ∈ rot (Trace.root q) '' {y | wulff S.c y})
    (hg : Integrable g) : (∫ x in E, g x) ≤ Trace.outsideCost S.c I := by
  apply le_trans _ (hw.single_solid hb hs hz hq hp hm hk hg)
  rw [← integral_indicator hE.meas]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]
  by_cases h : x ∈ E <;> simp [h]

end PlanarLJ.Cap.Calibration
