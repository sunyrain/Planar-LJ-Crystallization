import CapWindowCount
import CapRimLocal
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Window

open Push Classical
variable {X : Config ℝ} {M : Mesh} {B : Bulk ℝ} {J : KernelData B} {a b c : Pt}
  {δ L e : ℝ} {h : ℕ → ℕ} {Y : ℕ → Layer}

def exceptional (Z : Layer) (δ L : ℝ) :=
  ⋃ a ∈ failures Z.X δ, Metric.closedBall (Z.point a) (Z.ε*L)

theorem exceptional_compact (Z : Layer) (δ L : ℝ) : IsCompact (exceptional Z δ L) :=
  Finset.isCompact_biUnion _ (fun _ _ => isCompact_closedBall _ _)

theorem square_area (a : Pt) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall a r) = 4*r^2 := by
  have he : Metric.closedBall a r = (Metric.closedBall a.1 r) ×ˢ (Metric.closedBall a.2 r) := by
    ext x
    simp [Metric.mem_closedBall,Prod.dist_eq]
  rw [he,Real.closedBall_eq_Icc,Real.closedBall_eq_Icc]
  change (volume.prod volume).real (_ ×ˢ _) = _
  rw [measureReal_prod_prod,Real.volume_real_Icc_of_le (by linarith),
    Real.volume_real_Icc_of_le (by linarith)]
  ring

theorem exceptional_bound (Z : Layer) (H : M.Valid Z.X) (hb : B.correct)
    (hm : Margin J) (hs : Loose Z.X) (hd : 0 < δ) (hl : 0 < L) :
    volume.real (exceptional Z δ L) ≤ (12*L^2/threshold δ)*(Z.ε^2*delta B Z.X) := by
  unfold exceptional
  apply (measureReal_biUnion_finset_le _ _).trans
  have hp := threshold_pos hd
  simp only [square_area _ (mul_pos Z.pos hl).le,Finset.sum_const,nsmul_eq_mul]
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  have hh := failure_count H hb hm Z.sep.1 hs hd
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*(Z.ε*L)^2)]

theorem regular_off (Z : Layer) (δ : ℝ) (hl : 0 < L) (x : Pt)
    (hx : x ∉ exceptional Z δ L) : Regular Z.X δ L (Rim.preimageY Z x) := by
  intro a ha hd
  by_contra h
  apply hx
  exact Set.mem_iUnion₂.mpr ⟨a,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha,h⟩,by
    rw [Metric.mem_closedBall,dist_comm]
    have he := step_dist Z a (Rim.preimageY Z x)
    rw [Rim.preimage_point] at he
    exact he.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff).mpr ⟨hl.le,hd⟩) Z.pos.le)⟩

/-- Fixed microscopic windows miss the exceptional sites outside a
compact set of vanishing area. The implication holds pointwise. -/
theorem exceptional_limit (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J)
    (hd : 0 < δ) (hl : 0 < L) :
    Tendsto (fun j => volume.real (exceptional (Y j) δ L)) atTop (𝓝 0) := by
  obtain ⟨R,hr⟩ := hy.family
  have ht := ((hr.well.ready hy).excess_vanish hy hb hm).const_mul (12*L^2/threshold δ)
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  filter_upwards [hy.control,hr.well] with j hj hu
  exact exceptional_bound (Y j) hu hb hm hj.2.1 hd hl

theorem good_area (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J)
    {δ L : ℝ} (hd : 0 < δ) (hl : 0 < L) :
    ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop, ∃ M : Set Pt, MeasurableSet M ∧ volume M < ⊤ ∧
      volume.real M ≤ d ∧ ∀ᵐ x, x ∉ M → Regular (Y j).X δ L (Rim.preimageY (Y j) x) := by
  intro d hd'
  filter_upwards [(exceptional_limit hy hb hm hd hl).eventually_lt_const hd'] with j hj
  have hc := exceptional_compact (Y j) δ L
  exact ⟨_,hc.measurableSet,hc.measure_lt_top,hj.le,Eventually.of_forall (regular_off _ _ hl)⟩

end Window

end PlanarLJ.Cap
