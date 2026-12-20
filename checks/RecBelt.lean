import RecBoxes
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Recovery
open Classical
variable {B : Bulk ℝ} {P : Poly} {T : ℝ}

variable {J : ℕ} {ε : ℝ} {D : Layout B P J ε}
namespace Layout.Placement
variable (A : D.Placement T) {i j : Slot P} {x y : Pt}

open Set

private theorem unit_area {ν : Pt} (hu : unit ν) (U : Set Pt) :
    volume (coord ν ⁻¹' U) = volume U := by
  letI : Measure.IsAddHaarMeasure (volume : Measure Pt) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  have he : (coord ν).comp (coord ν) = LinearMap.id := LinearMap.ext (coord_sq hu)
  have hd := LinearMap.det_comp (coord ν) (coord ν)
  rw [he,LinearMap.det_id] at hd
  have hm : |LinearMap.det (coord ν)|^2 = 1 := by rw [sq_abs,pow_two,← hd]
  have h : |LinearMap.det (coord ν)| = 1 := by nlinarith [abs_nonneg (LinearMap.det (coord ν))]
  have hn : LinearMap.det (coord ν) ≠ 0 := abs_pos.mp (by linarith)
  rw [Measure.addHaar_preimage_linearMap volume hn,abs_inv,h,inv_one,ENNReal.ofReal_one,one_mul]

theorem belt_area (D : Layout B P J ε) (T : ℝ) (i : Slot P) :
    volume.real (belt D T i) = (D.p i.1).l*P.c i.1.val := by
  unfold Measure.real belt
  rw [unit_area (P.normal _ i.1.property)]
  change ((volume.prod volume) (_ ×ˢ _)).toReal = _
  rw [Measure.prod_prod,ENNReal.toReal_mul,← measureReal_def,← measureReal_def,
    Real.volume_real_Ioc,Real.volume_real_Ioc,max_eq_left (by linarith [D.large i.1]),
    max_eq_left (by linarith [absolute_unit i.1.property])]
  ring

theorem budget (ht : 1 < T) (I : Finset (Slot P)) (hi : ∀ i ∈ I, A.legal i) :
    (∑ i ∈ I, (D.p i.1).l*P.c i.1.val) ≤ 2*area P.g*T := by
  have hp : 0 < T := by linarith
  have hdis : (↑I : Set (Slot P)).PairwiseDisjoint (belt D T) := by
    apply Set.pairwiseDisjoint_iff.mpr
    rintro i h j _ ⟨x,hx,hx'⟩
    exact A.unique_box (hi _ h) (A.belt_wide _ hx) (A.belt_wide _ hx')
  have he : volume.real (⋃ i ∈ I, belt D T i) = ∑ i ∈ I, (D.p i.1).l*P.c i.1.val := by
    rw [measureReal_biUnion_finset hdis (fun i _ => (measurableSet_Ioc.prod measurableSet_Ioc).preimage
      (coord i.1.val).continuous_of_finiteDimensional.measurable) (fun i h =>
      ((measure_mono (show belt D T i ⊆ dilateP P T from fun _ hx =>
        (A.belt_in (hi _ h) hx).1)).trans_lt (dilate_compact P hp).measure_lt_top).ne)]
    exact Finset.sum_congr rfl (fun i _ => belt_area _ _ _)
  have hsub : (⋃ i ∈ I, belt D T i) ⊆ dilateP P T \ dilateP P (T-1) := by
    intro y hy
    obtain ⟨i,h,hy'⟩ := mem_iUnion₂.mp hy
    exact A.belt_in (hi _ h) hy'
  have hmono : dilateP P (T-1) ⊆ dilateP P T := by
    intro y hy w hw
    linarith only [hy w hw, absolute_unit hw]
  have h := measureReal_mono (μ := volume) hsub ((measure_mono diff_subset).trans_lt
    (dilate_compact P hp).measure_lt_top).ne
  rw [he,measureReal_diff hmono (dilate_compact P (sub_pos.mpr ht)).measurableSet
    (dilate_compact P hp).measure_lt_top.ne,dilate_area P hp,dilate_area P (sub_pos.mpr ht)] at h
  linarith only [h,show 0 ≤ area P.g from measureReal_nonneg]

theorem finite_slots (ht : 1 < T) :
    ∃ I : Finset (Slot P), (∀ i, i ∈ I ↔ A.legal i) ∧
      (I.card:ℝ)*P.r ≤ 2*area P.g*T := by
  let U := {i | A.legal i}
  have hb (I : Finset (Slot P)) (h : ↑I ⊆ U) : (I.card:ℝ)*P.r ≤ 2*area P.g*T := by
    apply le_trans _ (A.budget ht I (fun _ hi => h hi))
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i _
    exact (P.price _ i.1.property).1.trans
      (le_mul_of_one_le_left (absolute_unit i.1.property).le (by linarith [D.large i.1]))
  have hf := finite_by_weight P.hr hb
  exact ⟨hf.toFinset,fun i => hf.mem_toFinset,hb _ hf.coe_toFinset.le⟩

end Layout.Placement
end PlanarLJ.Recovery
