import CapSliceRange
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

variable {K : Set Pt} {x y : ℝ}

private theorem regular {a b : ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc a b) f) :
    ContinuousOn f (Set.Ioo a b) := by
  intro x hx
  let g := -f
  let m (y : ℝ) := (g y-g x)/(y-x)
  let C := |m a| + |m b| + 1
  have hp : 0 < C := by unfold C; positivity
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  refine ⟨ε/C,div_pos hε hp,?_⟩
  intro y hy hd
  by_cases he : y = x
  · simpa [he] using hε
  have hx' := Set.Ioo_subset_Icc_self hx
  have hy' := Set.Ioo_subset_Icc_self hy
  have h₁ : m a ≤ m y := hf.neg.secant_mono hx'
    (Set.left_mem_Icc.mpr (hx.1.trans hx.2).le) hy' hx.1.ne he hy.1.le
  have h₂ : m y ≤ m b := hf.neg.secant_mono hx' hy'
    (Set.right_mem_Icc.mpr (hx.1.trans hx.2).le) he hx.2.ne' hy.2.le
  have hm : |m y| ≤ C := by
    unfold C
    apply abs_le.mpr
    constructor <;> linarith only [h₁,h₂,neg_le_abs (m a),le_abs_self (m b),
      abs_nonneg (m a),abs_nonneg (m b)]
  rw [Real.dist_eq,lt_div_iff₀ hp] at hd
  have h₃ := mul_le_mul_of_nonneg_left hm (abs_nonneg (y-x))
  rw [show dist (f y) (f x) = |y-x| * |m y| by
    rw [Real.dist_eq,← abs_mul]
    unfold m g
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr he)]
    simp only [Pi.neg_apply,neg_sub_neg,abs_sub_comm]]
  exact h₃.trans_lt hd

theorem width_positive (hk : IsCompact K) (hc : Convex ℝ K) (ha : 0 < volume.real K)
    (hy : y ∈ Set.Ioo (low K) (high K)) : 0 < width K y := by
  have hpos : ∃ z, 0 < width K z := by
    by_contra! h
    have h₀ : width K = fun _ => 0 := funext fun t => le_antisymm (h t) (width_nonneg K t)
    rw [← width_integral hk,h₀,integral_zero] at ha
    exact ha.false
  obtain ⟨z,hz⟩ := hpos
  have hz' : z ∈ Set.Icc (low K) (high K) := by
    by_contra h
    exact hz.ne' (width_outside hk h)
  have hf := width_concave hk hc (nonempty ha)
  have hv := (hy.1.trans hy.2).le
  by_contra! h
  rcases lt_trichotomy z y with h'|rfl|h'
  · have hs := hf.slope_anti_adjacent hz' (Set.right_mem_Icc.mpr hv) h' hy.2
    exact (div_neg_of_neg_of_pos (sub_neg.mpr (h.trans_lt hz)) (sub_pos.mpr h')).not_ge
      ((div_nonneg (sub_nonneg.mpr (h.trans (width_nonneg K _)))
        (sub_nonneg.mpr hy.2.le)).trans hs)
  · exact hz.not_ge h
  have hs := hf.slope_anti_adjacent (Set.left_mem_Icc.mpr hv) hz' hy.1 h'
  exact (div_pos (sub_pos.mpr (h.trans_lt hz)) (sub_pos.mpr h')).not_ge
    (hs.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h.trans (width_nonneg K _)))
      (sub_nonneg.mpr hy.1.le)))

/-- Every positive-area compact convex target has a continuous,
strictly positive transverse density on the open projection interval.
Endpoint values need not be specified. -/
theorem target (hk : IsCompact K) (hc : Convex ℝ K) (ha : 0 < volume.real K) :
    Quant.Target (width K) (low K) (high K) where
  integrable := width_integrable hk
  nonneg := Eventually.of_forall (width_nonneg K)
  lt := height_pos hk ha
  positive _ hy := width_positive hk hc ha hy
  regular := regular (width_concave hk hc (nonempty ha))
  outside := Eventually.of_forall (fun _ => width_outside hk)

end PlanarLJ.Cap.Slice
