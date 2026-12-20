import CapBlowUpper
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push.Chain
open Smooth

open Blow
variable {χ : Pt → ℝ} {p n : Pt}

/-- Complementing the occupation and reversing the normal exchanges
the roles of the two members of each ordered pair. -/
theorem Mixed.flip (hm : Mixed χ p n) : Mixed (fun x => 1-χ x) p (-n) := by
  intro δ hδ
  filter_upwards [hm δ hδ] with r hr
  intro A B hA hB hA' hB' h
  have ho : ∀ x ∈ B, ∀ y ∈ A, 0 ≤ dot n (x-y) := by
    intro x hx y hy
    rw [show dot n (x-y) = dot (-n) (y-x) by simp [dot]; ring]
    exact h y hy x hx
  simpa only [sub_sub_cancel,mul_comm] using hr B A hB hA hB' hA' ho

private theorem half_bound (hi : Integrable χ)
    (hu : ∀ᵐ x, 0 ≤ χ x ∧ χ x ≤ 1) (r : ℝ) (n p : Pt) :
    (∫ x in Metric.closedBall p r, |χ x - (if dot n (x-p) < 0 then 1 else 0)|) ≤
    (∫ x in upper p n r 0, χ x) + (∫ x in upper p (-n) r 0, 1-χ x) := by
  let A := upper p n r 0
  let B := upper p (-n) r 0
  have hA : MeasurableSet A := upper_meas
  have hB : MeasurableSet B := upper_meas
  have hi' : IntegrableOn χ (Metric.closedBall p r) := hi.integrableOn
  have h₁ := hi'.indicator hA
  have h₂ := (complement hi').indicator hB
  have hh : (∫ x in Metric.closedBall p r, |χ x - (if dot n (x-p) < 0 then 1 else 0)|) ≤
      ∫ x in Metric.closedBall p r, A.indicator χ x + B.indicator (fun x => 1-χ x) x := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (h₁.add h₂)
    filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem measurableSet_closedBall]
      with x hx hx'
    change |χ x - (if dot n (x-p) < 0 then 1 else 0)| ≤
      A.indicator χ x + B.indicator (fun x => 1-χ x) x
    by_cases h : dot n (x-p) < 0
    · have ha : x ∉ A := fun ha => h.not_ge ha.2
      have hb : x ∈ B := ⟨hx',by
        change 0 ≤ dot (-n) (x-p)
        rw [Blow.dot_neg]; exact neg_nonneg.mpr h.le⟩
      rw [if_pos h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.2),
        Set.indicator_of_notMem ha,Set.indicator_of_mem hb,zero_add]
    · have ha : x ∈ A := ⟨hx',le_of_not_gt h⟩
      rw [if_neg h,sub_zero,abs_of_nonneg hx.1,Set.indicator_of_mem ha]
      by_cases hb : x ∈ B
      · rw [Set.indicator_of_mem hb]
        exact le_add_of_nonneg_right (sub_nonneg.mpr hx.2)
      rw [Set.indicator_of_notMem hb,add_zero]
  rw [integral_add h₁ h₂,setIntegral_indicator hA,setIntegral_indicator hB,
    Set.inter_eq_right.mpr (show A ⊆ Metric.closedBall p r from upper_sub),
    Set.inter_eq_right.mpr (show B ⊆ Metric.closedBall p r from upper_sub)] at hh
  exact hh

private theorem within_unit (hu : ∀ᵐ x, χ x = 0 ∨ χ x = 1) :
    ∀ᵐ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
  filter_upwards [hu] with x hx
  rcases hx with hx|hx <;> rw [hx] <;> norm_num

/-- The nonpure ordered interface has an oriented half-space limit at
all scales, with no subsequence extraction. -/
theorem half_space (hi : Integrable χ) (hu : ∀ᵐ x, χ x = 0 ∨ χ x = 1)
    (hn : unit n) (hm : Mixed χ p n) (h₀ : ¬ Pure χ p 0) (h₁ : ¬ Pure χ p 1) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0:ℝ),
      (∫ x in Metric.closedBall p r, |χ x - (if dot n (x-p) < 0 then 1 else 0)|) ≤
        δ*r^2 := by
  have hv := within_unit hu
  have hn' : unit (-n) := by simpa [unit,norm2,dot] using hn
  have h₀' : ¬ Pure (fun x => 1-χ x) p 1 := by
    intro h
    apply h₀
    intro δ hδ
    simpa only [sub_right_comm (1:ℝ) _ 1,sub_self,zero_sub,abs_neg,sub_zero]
      using h δ hδ
  intro δ hδ
  filter_upwards [upper_decay (fun _ => hi.integrableOn) (hv.mono (fun _ hx => hx.2))
      hn hm h₁ (δ/2) (half_pos hδ),
    upper_decay (fun _ => complement hi.integrableOn)
      (hv.mono (fun _ hx => sub_le_self _ hx.1)) hn' hm.flip h₀' (δ/2) (half_pos hδ)]
    with r hr hr'
  exact (half_bound hi hv r n p).trans (by linarith only [hr,hr'])

/-- A quantitative vacuum fraction for the comparison with the
phase at the interface. Only nonpurity of the full phase is used. -/
theorem vacuum_share (hi : Integrable χ) (hu : ∀ᵐ x, χ x = 0 ∨ χ x = 1)
    (hn : unit n) (hm : Mixed χ p n) (_h₀ : ¬ Pure χ p 0) (h₁ : ¬ Pure χ p 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), r^2 ≤ (∫ x in Metric.closedBall p r, 1-χ x) := by
  have hv := (within_unit hu).mono (fun _ hx => hx.2)
  filter_upwards [upper_decay (fun _ => hi.integrableOn) hv hn hm h₁ 1 one_pos,
    self_mem_nhdsWithin] with r hr hr'
  linarith only [hr,Blow.lower n (p := p) hi.integrableOn hv (show 0 < r from hr')]

end PlanarLJ.Cap.Push.Chain
