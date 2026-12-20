import CapQuantLaw
noncomputable section
open MeasureTheory Filter Topology
namespace PlanarLJ.Cap.Quant

/-- This quotient is zero wherever the source vanishes, including
plateaus of the transport at either endpoint of the target. -/
def speed (f g : ℝ → ℝ) (a b x : ℝ) := f x / g (move f g a b x)

namespace Target

variable {f g : ℝ → ℝ} {a b t : ℝ} {S : Set ℝ} (hg : Target g a b)
  (hf : Density f) (he : (∫ x, f x) = ∫ x, g x)
include hg hf he

theorem level_null (t : ℝ) : ∀ᵐ x, 0 < f x → move f g a b x ≠ t := by
  have h : ∀ᵐ y ∂law g, y ≠ t := by
    apply hg.toDensity.law_ae.mpr
    have hh : ∀ᵐ y, y ≠ t := by simp [ae_iff]
    exact hh.mono fun _ hn _ => hn
  rw [← hg.move_map hf he] at h
  exact hf.law_ae.mp (ae_of_ae_map (hg.move_continuous hf).measurable.aemeasurable h)

/-- Change variables by the transport against the reciprocal density on
an open subinterval. The reciprocal need not be bounded near the ends. -/
theorem speed_integral (ht : t ∈ Set.Icc a b) (hS : MeasurableSet S)
    (h : ∀ᵐ x, 0 < f x → (x ∈ S ↔ move f g a b x < t)) :
    (∫ x in S, speed f g a b x) = t - a := by
  let w := (Set.Ioo a t).indicator (fun y => (g y)⁻¹)
  have hh : Set.Ioo a t ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo le_rfl ht.2
  have hw : Measurable w := by
    dsimp only [w]
    rw [← Set.piecewise_eq_indicator]
    exact ((hg.regular.mono hh).inv₀ fun y hy =>
      (hg.positive y (hh hy)).ne').measurable_piecewise continuous_zero.continuousOn
        measurableSet_Ioo
  calc
    _ = ∫ x, f x * w (move f g a b x) := by
      rw [← integral_indicator hS]
      apply integral_congr_ae
      filter_upwards [hf.nonneg,h,hg.ae_move_deriv hf he] with x hx hi hd
      rcases hx.eq_or_lt with heq|hp
      · simp [Set.indicator,speed,← heq]
      have hm : move f g a b x ∈ Set.Ioo a t ↔ x ∈ S :=
        ⟨fun h' => (hi hp).mpr h'.2,fun hs => ⟨(hd hp).1.1,(hi hp).mp hs⟩⟩
      by_cases hs : x ∈ S
      · simp [w,hs,hm,speed,div_eq_mul_inv]
      simp [w,hs,hm]
    _ = ∫ y, g y * w y := hg.move_integral hf he hw
    _ = ∫ y, (Set.Ioo a t).indicator (fun _ => (1:ℝ)) y := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      by_cases hy : y ∈ Set.Ioo a t
      · simp only [w,Set.indicator_of_mem hy,mul_inv_cancel₀ (hg.positive y (hh hy)).ne']
      simp [w,hy]
    _ = _ := by
      rw [integral_indicator_const _ measurableSet_Ioo,Real.volume_real_Ioo_of_le ht.1,
        smul_eq_mul,mul_one]


theorem speed_total : (∫ x, speed f g a b x) = b - a := by
  rw [← setIntegral_univ]
  apply hg.speed_integral hf he (Set.right_mem_Icc.mpr hg.lt.le) MeasurableSet.univ
  filter_upwards [hg.ae_move_deriv hf he] with x hx hp
  exact ⟨fun _ => (hx hp).1.2,fun _ => Set.mem_univ _⟩

theorem speed_integrable : Integrable (speed f g a b) := by
  by_contra h
  have hh := hg.speed_total hf he
  rw [integral_undef h] at hh
  exact (sub_pos.mpr hg.lt).ne hh

theorem speed_cum (u : ℝ) : cum (speed f g a b) u = move f g a b u - a := by
  apply hg.speed_integral hf he (hg.move_mem f u) measurableSet_Iic
  filter_upwards [hg.level_null hf he (move f g a b u)] with x hx hp
  exact ⟨fun h => lt_of_le_of_ne (hg.move_mono hf h) (hx hp),
    fun h => le_of_not_gt fun h' => h.not_ge (hg.move_mono hf h'.le)⟩

theorem move_primitive : move f g a b = fun u => a + cum (speed f g a b) u := by
  ext u
  rw [hg.speed_cum hf he]
  ring

theorem move_sub (x y : ℝ) :
    move f g a b y - move f g a b x = ∫ u in x..y, speed f g a b u := by
  rw [← cum_sub (hg.speed_integrable hf he),hg.speed_cum hf he,hg.speed_cum hf he]
  ring

theorem ae_deriv : ∀ᵐ x, HasDerivAt (move f g a b) (speed f g a b x) x := by
  filter_upwards [ae_cum_deriv (hg.speed_integrable hf he)] with x hx
  rw [hg.move_primitive hf he]
  exact hx.const_add _

end Target

end PlanarLJ.Cap.Quant
