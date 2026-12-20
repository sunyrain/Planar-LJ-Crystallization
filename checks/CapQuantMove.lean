import CapQuantBase
noncomputable section
open MeasureTheory Filter Topology
namespace PlanarLJ.Cap.Quant

def inverse (g : ℝ → ℝ) (a b t : ℝ) :=
  Function.invFunOn (cum g) (Set.Icc a b) (max 0 (min t (∫ x, g x)))

def move (f g : ℝ → ℝ) (a b x : ℝ) := inverse g a b (cum f x)

variable {f g : ℝ → ℝ} {a b x y t : ℝ}

namespace Target
variable (hg : Target g a b)
include hg

theorem left : cum g a = 0 := by
  rw [cum,integral_Iic_eq_integral_Iio]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae hg.outside,ae_restrict_mem measurableSet_Iio]
    with u h hu
  exact h (fun he => hu.not_ge he.1)

theorem right : cum g b = ∫ x, g x := by
  have hh := intervalIntegral.integral_Iic_add_Ioi (b:=b)
    hg.integrable.integrableOn hg.integrable.integrableOn
  have he : (∫ x in Set.Ioi b, g x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae hg.outside,ae_restrict_mem measurableSet_Ioi]
      with u h hu
    exact h (fun hk => hu.not_ge hk.2)
  rwa [he,add_zero] at hh

theorem inside_deriv (hx : x ∈ Set.Ioo a b) : HasDerivAt (cum g) (g x) x :=
  cum_deriv hg.integrable (hg.regular.continuousAt (Ioo_mem_nhds hx.1 hx.2))

theorem strict : StrictMonoOn (cum g) (Set.Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cum_continuous hg.integrable).continuousOn
  rw [interior_Icc]
  exact fun x hx => (hg.inside_deriv hx).deriv.symm ▸ hg.positive x hx

theorem mass_pos : 0 < ∫ x, g x := by
  have h := hg.strict (Set.left_mem_Icc.mpr hg.lt.le) (Set.right_mem_Icc.mpr hg.lt.le) hg.lt
  rwa [hg.left,hg.right] at h

theorem chosen (t : ℝ) : inverse g a b t ∈ Set.Icc a b ∧
    cum g (inverse g a b t) = max 0 (min t (∫ x, g x)) := by
  apply Function.invFunOn_pos
  apply intermediate_value_Icc hg.lt.le (cum_continuous hg.integrable).continuousOn
  rw [hg.left,hg.right]
  exact ⟨le_max_left _ _,max_le hg.mass_pos.le (min_le_right _ _)⟩

theorem inverse_mono : Monotone (inverse g a b) := by
  intro x y h
  rw [← hg.strict.le_iff_le (hg.chosen x).1 (hg.chosen y).1,
    (hg.chosen x).2,(hg.chosen y).2]
  exact max_le_max le_rfl (min_le_min h le_rfl)

theorem inverse_continuous : Continuous (inverse g a b) := by
  let c := fun t => max (0:ℝ) (min t (∫ x, g x))
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_order.mpr
  constructor
  · intro u hu
    by_cases h : u < a
    · exact Eventually.of_forall fun y => h.trans_le (hg.chosen y).1.1
    have hs : u ∈ Set.Icc a b := ⟨le_of_not_gt h,hu.le.trans (hg.chosen t).1.2⟩
    have he : cum g u < c t := (hg.strict hs (hg.chosen t).1 hu).trans_eq (hg.chosen t).2
    filter_upwards [(hc.tendsto t).eventually_const_lt he] with y hy
    exact (hg.strict.lt_iff_lt hs (hg.chosen y).1).mp (hy.trans_eq (hg.chosen y).2.symm)
  intro u hu
  by_cases h : b < u
  · exact Eventually.of_forall fun y => lt_of_le_of_lt (hg.chosen y).1.2 h
  have hs : u ∈ Set.Icc a b := ⟨(hg.chosen t).1.1.trans hu.le,le_of_not_gt h⟩
  have he : c t < cum g u := (hg.chosen t).2.symm.trans_lt (hg.strict (hg.chosen t).1 hs hu)
  filter_upwards [(hc.tendsto t).eventually_lt_const he] with y hy
  exact (hg.strict.lt_iff_lt (hg.chosen y).1 hs).mp ((hg.chosen y).2.trans_lt hy)

theorem cum_inverse (ht : t ∈ Set.Icc 0 (∫ x, g x)) : cum g (inverse g a b t) = t := by
  rw [(hg.chosen t).2,min_eq_left ht.2,max_eq_right ht.1]

theorem inverse_inside (ht : t ∈ Set.Ioo 0 (∫ x, g x)) :
    inverse g a b t ∈ Set.Ioo a b := by
  rw [Set.mem_Ioo,← hg.strict.lt_iff_lt (Set.left_mem_Icc.mpr hg.lt.le) (hg.chosen t).1,
    ← hg.strict.lt_iff_lt (hg.chosen t).1 (Set.right_mem_Icc.mpr hg.lt.le),
    hg.left,hg.right,hg.cum_inverse (Set.Ioo_subset_Icc_self ht)]
  exact ht

theorem inverse_deriv (ht : t ∈ Set.Ioo 0 (∫ x, g x)) :
    HasDerivAt (inverse g a b) (g (inverse g a b t))⁻¹ t := by
  have hi := hg.inverse_inside ht
  apply HasDerivAt.of_local_left_inverse hg.inverse_continuous.continuousAt
    (hg.inside_deriv hi) (hg.positive _ hi).ne'
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
  exact hg.cum_inverse hu

theorem move_mem (f : ℝ → ℝ) (x : ℝ) : move f g a b x ∈ Set.Icc a b :=
  (hg.chosen _).1

theorem move_mono (hf : Density f) : Monotone (move f g a b) :=
  hg.inverse_mono.comp hf.mono

theorem move_continuous (hf : Density f) : Continuous (move f g a b) :=
  hg.inverse_continuous.comp (cum_continuous hf.integrable)

theorem move_deriv (hx : HasDerivAt (cum f) (f x) x)
    (hi : cum f x ∈ Set.Ioo 0 (∫ t, g t)) :
    HasDerivAt (move f g a b) (f x/g (move f g a b x)) x := by
  rw [div_eq_inv_mul]
  exact (hg.inverse_deriv hi).comp x hx

variable (hf : Density f) (he : (∫ x, f x) = ∫ x, g x)
include hf he

theorem cum_move (x : ℝ) : cum g (move f g a b x) = cum f x :=
  hg.cum_inverse (he ▸ hf.bounds x)

theorem ae_move_deriv : ∀ᵐ x, 0 < f x →
    move f g a b x ∈ Set.Ioo a b ∧ 0 < g (move f g a b x) ∧
    HasDerivAt (move f g a b) (f x/g (move f g a b x)) x := by
  filter_upwards [ae_cum_deriv hf.integrable] with x hx hp
  have hi : cum f x ∈ Set.Ioo 0 (∫ t, g t) := he ▸ hf.interior hx hp
  have hh := hg.inverse_inside hi
  exact ⟨hh,hg.positive _ hh,hg.move_deriv hx hi⟩

end Target

end PlanarLJ.Cap.Quant
