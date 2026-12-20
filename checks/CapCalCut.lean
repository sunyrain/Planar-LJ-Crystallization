import CapCalBlend
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

variable {μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {I : Interface G}
  {B : Bulk ℝ} {S : Surface ℝ} {A D E : Set Pt} {b q : Pt} {t : ℝ}

def ramp (b : Pt) (t : ℝ) (n : ℕ) (q : Pt) :=
  min (max ((n:ℝ)*(t-dot b q)) 0) 1

theorem mixer (hb : unit b) (t : ℝ) (n : ℕ) : Mixer (ramp b t n) n := by
  refine ⟨by positivity,?_,fun q => ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩,?_⟩
  · unfold ramp dot
    fun_prop
  intro p q
  unfold ramp
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _)]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    abs_sub_comm,← dot_diff]
  have he := Trace.dot_le b (p-q)
  rw [show norm2 b = 1 from hb,Real.sqrt_one,one_mul] at he
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

theorem ramp_below (h : dot b q < t) : ∀ᶠ n in atTop, ramp b t n q = 1 := by
  have hh := sub_pos.mpr h
  obtain ⟨N,hn⟩ := exists_nat_gt (1/(t-dot b q))
  filter_upwards [eventually_ge_atTop N] with n hn'
  exact min_eq_right ((div_le_iff₀ hh).mp
    (hn.le.trans (Nat.cast_le.mpr hn')) |>.trans (le_max_left _ _))

theorem ramp_above (h : t ≤ dot b q) (n : ℕ) : ramp b t n q = 0 := by
  rw [ramp,max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (sub_nonpos.mpr h)),min_eq_left zero_le_one]

private theorem source_limit (hz : Continuum.Field B I) (he : Knothe.Source E)
    (a : ℝ) (w : ℕ → Pt → ℝ) (hm : ∀ n, Measurable (w n))
    (hr : ∀ n q, w n q ∈ Set.Icc (0:ℝ) 1)
    (hl : ∀ᵐ x ∂volume.restrict E, unit (z x) ∧ ∀ᶠ n in atTop, w n (z x) = 1) :
    Tendsto (fun n => ∫ x, (solid z x * w n (z x)) * E.indicator (fun _ => a) x)
      atTop (𝓝 (a*volume.real E)) := by
  obtain ⟨_,_,_,hp⟩ := hz.bounded
  have hi := (bounded_parts hp hz.integrable).2.2
  have h₀ : (∫ x, E.indicator (fun _ => a) x) = a*volume.real E := by
    rw [integral_indicator_const _ he.meas,smul_eq_mul,mul_comm]
  rw [← h₀]
  apply tendsto_integral_of_dominated_convergence (E.indicator (fun _ => |a|)) _
    (source_int he |a|)
  · intro n
    filter_upwards [hi.unit] with x hx
    by_cases hu : x ∈ E
    · rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu,Real.norm_eq_abs,abs_mul,abs_mul,
        abs_of_nonneg (hr _ _).1]
      exact mul_le_of_le_one_left (abs_nonneg _)
        ((mul_le_of_le_one_left (hr n (z x)).1 hx).trans (hr _ _).2)
    simp [hu]
  · filter_upwards [(ae_restrict_iff' he.meas).mp hl] with x hx
    apply tendsto_const_nhds.congr'
    by_cases hu : x ∈ E
    · filter_upwards [(hx hu).2] with n hn
      simp [hn,show solid z x = 1 from (hx hu).1]
    filter_upwards with n
    simp [hu]
  intro n
  exact (hi.integrable.aestronglyMeasurable.mul
    ((hm n).comp_aemeasurable hz.integrable.aemeasurable).aestronglyMeasurable).mul
    (source_int he a).aestronglyMeasurable

/-- A threshold may charge labels. Assign equality to the second set.
The slope can grow arbitrarily fast since the interior variation is zero. -/
theorem Supplies.split_lower [IsFiniteMeasure μ] (h : Supplies S)
    (hb : B.correct) (hs : S.correct B Real.sqrt) (hz : Continuum.Field B I)
    (ht : Trace.insideCost I = 0) (hA : Knothe.Source A) (hD : Knothe.Source D)
    (hu : unit b)
    (ha : ∀ᵐ x ∂volume.restrict A, unit (z x) ∧ dot b (z x) < t)
    (hd : ∀ᵐ x ∂volume.restrict D, unit (z x) ∧ t ≤ dot b (z x)) :
    2 * √(S.A * volume.real A) + 2 * √(S.A * volume.real D) ≤
      Trace.outsideCost S.c I := by
  obtain ⟨r,hr,hr',hr''⟩ := source_scale hA hs
  obtain ⟨s,hs',h₁,h₂⟩ := source_scale hD hs
  obtain ⟨κ,F,_,hf,hw⟩ := h _ hA _ hr hr'
  obtain ⟨η,J,_,hj,hy⟩ := h _ hD _ hs' h₁
  have ha' := source_limit hz hA (2*r) (ramp b t)
    (fun n => (mixer hu t n).measurable) (fun n => (mixer hu t n).range)
    (ha.mono fun _ hx => ⟨hx.1,ramp_below hx.2⟩)
  have hd' := source_limit hz hD (2*s) (fun n q => 1 - ramp b t n q)
    (fun n => measurable_const.sub (mixer hu t n).measurable)
    (fun n q => ⟨sub_nonneg.mpr ((mixer hu t n).range q).2,
      sub_le_self _ ((mixer hu t n).range q).1⟩)
    (hd.mono fun _ hx => ⟨hx.1,Eventually.of_forall fun n => by simp [ramp_above hx.2]⟩)
  rw [← hr'',← h₂]
  apply le_of_tendsto' (ha'.add hd')
  exact fun n => hf.combine_lower hj hb hs hz ht (mixer hu t n)
    (source_int hA _) (source_int hD _) (fun q hq => set_weak hA.meas (hw q hq))
    (fun q hq => set_weak hD.meas (hy q hq))

end PlanarLJ.Cap.Calibration
