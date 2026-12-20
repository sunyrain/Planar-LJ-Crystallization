import CapOptFillMix
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Optimum
open Smooth

open Knothe Slice Quant
open scoped ContDiff

namespace Fill

variable {E K : Set Pt} {T R : Pt → Pt}

/-- Complementary smooth transitions in a horizontal strip. The common
compact cutoff is identically one in a neighbourhood of the source. -/
def pane (E : Set Pt) (y : ℝ) (s : Bool) (n : ℕ) (p : Pt) :=
  Calibration.mask (closure E) 0 p * gate s e₂ y n p

theorem pane_test (he : Source E) (y : ℝ) (s : Bool) (n : ℕ) :
    Test (pane E y s n) :=
  gate_test (Calibration.mask_test he.bounded.isCompact_closure 0) s e₂ y n

theorem pane_nonneg (E : Set Pt) (y : ℝ) (s : Bool) (n : ℕ) (p : Pt) :
    0 ≤ pane E y s n p :=
  mul_nonneg (Calibration.mask_range (closure E) 0 p).1 (gate_range s e₂ y n p).1

theorem combo_mem (hk : Hex K) (ht : ∀ p, T p ∈ K) (hr : ∀ p, R p ∈ K)
    (E : Set Pt) (y : ℝ) (n : ℕ) (p : Pt) :
    scaled T (pane E y true n) p + scaled R (pane E y false n) p ∈ K := by
  have hg := hk.convex (ht p) (hr p) (gate_range true e₂ y n p).1
    (gate_range false e₂ y n p).1 (by simp [gate,shade])
  have hm := Calibration.mask_range (closure E) 0 p
  have hh := hk.convex hg hk.origin_mem hm.1 (sub_nonneg.mpr hm.2) (by ring)
  simpa only [scaled,pane,mul_smul,smul_zero,add_zero,smul_add] using hh

theorem pane_limit (he : Source E) (s : Bool) (y : ℝ) :
    Tendsto (fun n => ∫ p in E ∩ side s e₂ y, pane E y s n p) atTop
      (𝓝 (volume.real (E ∩ side s e₂ y))) := by
  have hi : IntegrableOn (Calibration.mask (closure E) 0) (E ∩ side s e₂ y) :=
    (Calibration.mask_test he.bounded.isCompact_closure 0).integrable.integrableOn
  have hh := gate_limit hi s e₂ y
  rw [Measure.restrict_restrict (side_meas s e₂ y),
    Set.inter_eq_right.mpr Set.inter_subset_right] at hh
  have hh' : (∫ p in E ∩ side s e₂ y, Calibration.mask (closure E) 0 p) =
      volume.real (E ∩ side s e₂ y) := by
    rw [setIntegral_congr_fun (he.meas.inter (side_meas s e₂ y))
      (show Set.EqOn _ (fun _ => (1:ℝ)) (E ∩ side s e₂ y) from
        fun _ hp => (Calibration.mask_one (subset_closure hp.1) 0).eq_of_nhds),
      setIntegral_const,smul_eq_mul,mul_one]
  rw [hh'] at hh
  exact hh

theorem shade_zero (s : Bool) {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) :
    deriv (shade s) x = 0 := by
  have hr (z : ℝ) : shade s z ∈ Set.Icc (0:ℝ) 1 := by
    cases s
    · exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
        sub_le_self _ (Real.smoothTransition.nonneg _)⟩
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have he : shade s x = 0 ∨ shade s x = 1 := by
    rcases hx with h|h
    · cases s <;> simp [shade,Real.smoothTransition.zero_of_nonpos h]
    cases s <;> simp [shade,Real.smoothTransition.one_of_one_le h]
  rcases he with h|h
  · apply IsLocalMin.deriv_eq_zero
    exact Eventually.of_forall fun z => h.trans_le (hr z).1
  apply IsLocalMax.deriv_eq_zero
  exact Eventually.of_forall fun z => (hr z).2.trans_eq h.symm

theorem shade_bound (s : Bool) : ∃ C, 0 ≤ C ∧ ∀ x, ‖deriv (shade s) x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((shade_smooth s).continuous_deriv (by simp)).continuousOn
  have hc := (norm_nonneg _).trans (hC 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨C,hc,fun x => ?_⟩
  rcases le_total x 0 with h|h
  · simpa only [shade_zero s (Or.inl h),norm_zero] using hc
  rcases le_total x 1 with k|k
  · exact hC x ⟨h,k⟩
  simpa only [shade_zero s (Or.inr k),norm_zero] using hc

theorem pane_deriv (he : Source E) (s : Bool) (y : ℝ) (n : ℕ)
    (T : Pt → Pt) {p : Pt} (hp : p ∈ E) :
    work T (pane E y s n) p =
      deriv (shade s) (n * (p.2 - y)) * (n * (T p).2) := by
  let A := (n:ℝ) * (p.2 - y)
  let B := (n:ℝ) * (T p).2
  have hl : HasDerivAt (fun z : ℝ => A+B*z) B 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℝ)).const_mul B).const_add A
  have hd : HasDerivAt (fun z : ℝ => shade s (A+B*z)) (deriv (shade s) A * B) 0 := by
    simpa only [Function.comp_def,mul_zero,add_zero] using
      (((shade_smooth s).differentiable (by simp) _).hasDerivAt.comp (0:ℝ) hl)
  have hc : Tendsto (fun z : ℝ => p + z • T p) (𝓝 0) (𝓝 p) := by
    simpa only [zero_smul,add_zero] using
      (show Continuous (fun z : ℝ => p + z • T p) by fun_prop).tendsto 0
  apply (along_line (pane_test he y s n) p (T p)).unique
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually (Calibration.mask_one (subset_closure hp) 0)] with z hz
  change Calibration.mask (closure E) 0 (p + z • T p) = 1 at hz
  simp only [pane,hz,one_mul,gate,e₂,dot,Prod.snd_add,Prod.smul_snd,smul_eq_mul,
    zero_mul,zero_add]
  unfold A B
  congr 1
  ring

end Fill

end PlanarLJ.Cap.Optimum
