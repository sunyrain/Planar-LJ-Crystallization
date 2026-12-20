import CapBlowSquare
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push.Chain
open Smooth

namespace Blow

variable {f : Pt → ℝ} {n p : Pt} {r s : ℝ}

theorem const_on (p : Pt) (r : ℝ) :
    IntegrableOn (fun _ : Pt => (1:ℝ)) (Metric.closedBall p r) :=
  integrableOn_const measure_closedBall_lt_top.ne

theorem complement (hi : IntegrableOn f (Metric.closedBall p r)) :
    IntegrableOn (fun x => 1-f x) (Metric.closedBall p r) :=
  (const_on p r).sub hi

private theorem absent_mono (hi : ∀ r, IntegrableOn f (Metric.closedBall p r))
    (hu : ∀ᵐ x, f x ≤ 1) :
    Monotone (fun r => ∫ x in Metric.closedBall p r, 1-f x) := by
  intro r s hrs
  exact setIntegral_mono_set (complement (hi s))
    (ae_restrict_of_ae (hu.mono (fun _ hx => sub_nonneg.mpr hx)))
    (Eventually.of_forall (fun _ hx => Metric.closedBall_subset_closedBall hrs hx))

theorem lower (n : Pt) (hi : IntegrableOn f (Metric.closedBall p r))
    (hu : ∀ᵐ x, f x ≤ 1) (hr : 0 < r) :
    2*r^2 ≤ (∫ x in upper p n r 0, f x) + (∫ x in Metric.closedBall p r, 1-f x) := by
  have hs : upper p n r 0 ⊆ Metric.closedBall p r := upper_sub
  have h := setIntegral_mono_set (s := upper p n r 0) (complement hi)
    (ae_restrict_of_ae (hu.mono (fun _ hx => sub_nonneg.mpr hx)))
    (Eventually.of_forall (fun _ hx => hs hx))
  rw [integral_sub ((const_on p r).mono_set hs) (hi.mono_set hs),
    setIntegral_const,smul_eq_mul,mul_one] at h
  linarith only [h,half_area n p hr.le]

private theorem strip_mass (hn : unit n) (hi : IntegrableOn f (Metric.closedBall p r))
    (hu : ∀ᵐ x, f x ≤ 1) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∫ x in upper p n r 0, f x) - (∫ x in upper p n r (2*s), f x) ≤ 8*r*s := by
  have hsub : upper p n r (2*s) ⊆ upper p n r 0 := by
    intro x hx
    exact ⟨hx.1,(show 0 ≤ 2*s by positivity).trans hx.2⟩
  have hT : upper p n r 0 \ upper p n r (2*s) ⊆ Metric.closedBall p r :=
    Set.diff_subset.trans upper_sub
  have h := setIntegral_mono_ae (hi.mono_set hT) ((const_on p r).mono_set hT) hu
  rw [integral_diff upper_meas (hi.mono_set upper_sub) hsub,
    setIntegral_const,smul_eq_mul,mul_one] at h
  exact h.trans (strip_area p hn hr hs)

/-- Removing a thin strip gives an ordered pair with a concentric
smaller square. The upper mass left after removal is the denominator
in the ordered-pair estimate. -/
private theorem trigger (hi : ∀ r, IntegrableOn f (Metric.closedBall p r))
    (hu : ∀ᵐ x, f x ≤ 1) (hn : unit n) (hm : Mixed f p n) (d : ℝ) (hd : 0 < d) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0:ℝ),
      d*r^2 ≤ (∫ x in upper p n r 0, f x) →
      (∫ x in Metric.closedBall p (t*r), 1-f x) ≤ η*(t*r)^2 := by
  let t := min (1/2) (d/16)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht' : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨t,ht,ht',fun η hη => ?_⟩
  filter_upwards [hm (d/2*η*t^2) (by positivity),self_mem_nhdsWithin] with r hr hr'
  change 0 < r at hr'
  intro hF
  have htr : 0 < t*r := mul_pos ht hr'
  have hL : d/2*r^2 ≤ (∫ x in upper p n r (2*(t*r)), f x) := by
    have h₁ := strip_mass hn (hi r) hu hr'.le htr.le
    have h₂ := mul_le_mul_of_nonneg_right (show t ≤ d/16 from min_le_right _ _) (sq_nonneg r)
    linarith only [h₁,h₂,hF]
  have h := hr _ _ upper_meas measurableSet_closedBall upper_sub
    (Metric.closedBall_subset_closedBall (mul_le_of_le_one_left hr'.le ht'.le))
    (ordered hn htr.le)
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by positivity : 0 < d/2*r^2) hL)
  refine h.trans ?_
  rw [show d/2*η*t^2*r^4 = d/2*r^2*(η*(t*r)^2) by ring]
  exact mul_le_mul_of_nonneg_right hL (by positivity)

/-- At every point that is not purely occupied, the upper-half
occupation is negligible at all sufficiently small scales. -/
theorem upper_decay (hi : ∀ r, IntegrableOn f (Metric.closedBall p r))
    (hu : ∀ᵐ x, f x ≤ 1) (hn : unit n) (hm : Mixed f p n) (hp : ¬ Pure f p 1) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0:ℝ), (∫ x in upper p n r 0, f x) ≤ δ*r^2 := by
  refine iterate (F := fun r => ∫ x in upper p n r 0, f x) (absent_mono hi hu)
    (fun r => lower n (hi r) hu) (trigger hi hu hn hm) ?_
  intro h
  apply hp
  intro η hη
  filter_upwards [h η hη] with r hr
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hr
  filter_upwards [ae_restrict_of_ae hu] with x hx
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx)]

end Blow
end PlanarLJ.Cap.Push.Chain
