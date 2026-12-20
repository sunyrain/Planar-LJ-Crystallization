import CapOptFillGate
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Optimum
open Smooth

open Knothe Slice Quant
open scoped ContDiff

namespace Fill

variable {E : Set Pt} {T : Pt → Pt} {y a : ℝ} {s : Bool}

theorem area_lower (he : Source E) (y : ℝ) :
    volume.real (lower E e₂ y) = cum (width E) y := by
  have hr : rot (e₂.2,-e₂.1) ⁻¹' E = E := by
    ext p
    simp [rot,e₂]
  rw [he.below_eq (u := e₂) (by norm_num [unit,norm2,dot,e₂]),hr]

private theorem lower_iff (E : Set Pt) (p : Pt) (y : ℝ) :
    p ∈ lower E e₂ y ↔ p ∈ E ∧ p.2 ≤ y := by
  simp [lower,below,above,dot,e₂]

/-- A strip estimate for the term introduced by the cutoff. -/
theorem strip_bound (he : Source E) (h : Drives (E ∩ side s e₂ y) a T) :
    ∃ L : ℝ, ∀ n : ℕ, 0 < n →
      ‖∫ p in E, work T (pane E y s n) p‖ ≤
        L * (n * (cum (width E) (y + 1/n) - cum (width E) y)) := by
  obtain ⟨C,hc,hC⟩ := shade_bound s
  obtain ⟨B,hB⟩ := h.bounded
  refine ⟨C*B,fun n hn => ?_⟩
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  let S := lower E e₂ (y + 1/n) \ lower E e₂ y
  have hS : MeasurableSet S := (he.lower_meas _ _).diff (he.lower_meas _ _)
  have hs : S ⊆ E := fun _ hx => hx.1.1
  have ha : volume.real S = cum (width E) (y + 1/n) - cum (width E) y := by
    have hl : lower E e₂ y ⊆ lower E e₂ (y + 1/n) := by
      intro p hp
      rw [lower_iff] at hp ⊢
      exact ⟨hp.1,hp.2.trans (le_add_of_nonneg_right (by positivity))⟩
    rw [measureReal_diff hl (he.lower_meas _ _)
      (he.bounded.subset Set.inter_subset_left).measure_lt_top.ne,
      area_lower he,area_lower he]
  have hi : IntegrableOn (fun _ => C*(n*B)) E :=
    integrableOn_const he.bounded.measure_lt_top.ne
  calc
    _ ≤ ∫ p in E, S.indicator (fun _ => C*(n*B)) p := by
      apply norm_integral_le_of_norm_le (hi.indicator hS)
      filter_upwards [ae_restrict_mem he.meas] with p hp
      rw [pane_deriv he s y n T hp]
      by_cases hx : p ∈ S
      · rw [Set.indicator_of_mem hx,norm_mul,norm_mul,Real.norm_of_nonneg hpos.le]
        exact mul_le_mul (hC _) (mul_le_mul_of_nonneg_left
          ((norm_snd_le _).trans (hB p)) hpos.le) (by positivity) hc
      have hz : n * (p.2 - y) ≤ 0 ∨ 1 ≤ n * (p.2 - y) := by
        rcases le_or_gt p.2 y with k|h'
        · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr k))
        right
        rw [mul_comm,← div_le_iff₀ hpos]
        exact le_of_not_gt fun hl => hx ⟨(lower_iff E p _).mpr
          ⟨hp,by linarith only [hl]⟩,fun h'₀ => h'.not_ge ((lower_iff E p y).mp h'₀).2⟩
      rw [Set.indicator_of_notMem hx,shade_zero s hz,zero_mul,norm_zero]
    _ = _ := by
      rw [setIntegral_indicator hS,Set.inter_eq_right.mpr hs,setIntegral_const,
        smul_eq_mul,ha]
      ring

theorem strip_vanish (he : Source E) (hd : HasDerivAt (cum (width E)) 0 y)
    (h : Drives (E ∩ side s e₂ y) a T) :
    Tendsto (fun n => ∫ p in E, work T (pane E y s n) p) atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := strip_bound he h
  have hh : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    change 1/(n:ℝ) ≠ 0
    positivity
  have hl := ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hh).const_mul L
  simp only [Function.comp_def,one_div,inv_inv,smul_eq_mul,mul_zero] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hl
  filter_upwards [eventually_gt_atTop 0] with n hn
  simpa only [one_div] using hL n hn

theorem charge_limit (he : Source E) (hd : HasDerivAt (cum (width E)) 0 y)
    (hf : Source (E ∩ side s e₂ y)) (h : Drives (E ∩ side s e₂ y) a T) :
    Tendsto (fun n => ∫ p in E, charge (E ∩ side s e₂ y) a T (pane E y s n) p)
      atTop (𝓝 (2*a*volume.real (E ∩ side s e₂ y))) := by
  have hh := ((pane_limit he s y).const_mul (2*a)).add (strip_vanish he hd h)
  rw [add_zero] at hh
  exact hh.congr' (Eventually.of_forall fun n =>
    (charge_integral hf Set.inter_subset_left h (pane_test he y s n)).symm)

end Fill

end PlanarLJ.Cap.Optimum
