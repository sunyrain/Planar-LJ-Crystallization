import CapSliceMotion
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Travel
open Slice Body Real
variable {M x y u v s r t a b C d : ℝ} {K : Set Pt} {f g : ℝ → ℝ}

/-- Every point has a smooth upper contact with bounded derivative.
The function itself is allowed to have corners. -/
def Touched (f : ℝ → ℝ) (C : ℝ) :=
  ∀ x, ∃ g : ℝ → ℝ, ∃ d, HasDerivAt g d x ∧ g x = f x ∧
    (∀ᶠ y in 𝓝 x, f y ≤ g y) ∧ |d| ≤ C

theorem Touched.forward (h : Touched f C) (hf : Continuous f) (hab : a ≤ b) :
    f b - f a ≤ C * (b-a) := by
  let B := fun t => C * (t-a) + f a
  have hd (t) : HasDerivAt B C t := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' t).sub_const a).const_mul C).add_const (f a))
  suffices hh : ∀ ⦃t⦄, t ∈ Set.Icc a b → f t ≤ B t from
    sub_le_iff_le_add.mpr (hh (Set.right_mem_Icc.mpr hab))
  apply image_le_of_liminf_slope_right_le_deriv_boundary hf.continuousOn (B' := fun _ => C)
    (by simp [B]) (by unfold B; fun_prop) (fun x _ => (hd x).hasDerivWithinAt)
  intro x _ r hr
  obtain ⟨g,d,hg,he,ht,hb⟩ := h x
  have hl := (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2
  apply Eventually.frequently
  filter_upwards [hl.eventually_lt_const ((le_abs_self d).trans_lt (hb.trans_lt hr)),
    self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with y hy hx hh
  change x < y at hx
  rw [slope_def_field,he] at hy
  rw [slope_def_field]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (sub_le_sub hh le_rfl) (sub_nonneg.mpr hx.le)) hy

theorem Touched.bound (h : Touched f C) (hf : Continuous f) (a b : ℝ) :
    f b - f a ≤ C * |b-a| := by
  rcases le_total a b with hab|hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact h.forward hf hab
  have hr : Touched (fun x => f (-x)) C := by
    intro x
    obtain ⟨g,d,hg,he,ht,hb⟩ := h (-x)
    have hs := hg.comp x (hasDerivAt_id' x).neg
    refine ⟨fun u => g (-u),d * -1,hs,he,?_,by simpa using hb⟩
    exact (continuous_id.neg.continuousAt (x := x)).eventually ht
  rw [abs_of_nonpos (sub_nonpos.mpr hab)]
  simpa only [neg_neg,neg_sub,neg_sub_neg] using
    hr.forward (hf.comp continuous_id.neg) (neg_le_neg hab)

end Travel

end PlanarLJ.Cap
