import SelectionThree
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

/-- P is the exterior energy measure, T the variation restricted to the
density-one region. The carrier separates their masses. No density bound on
the defect count enters the energy comparison. -/
structure Charges (μ P T : Measure Pt) : Prop where
  exterior : ∀ A, MeasurableSet A → P.real A ≤ μ.real A
  interior : ∀ A, MeasurableSet A → T.real A / 6 ≤ μ.real A
  carrier : ∃ D, MeasurableSet D ∧ P D = 0 ∧ T Dᶜ = 0

variable {μ P T : Measure Pt} [IsFiniteMeasure μ] [IsFiniteMeasure P] [IsFiniteMeasure T]
  {M σ e : ℝ}

theorem add_charges (H : Charges μ P T) {A : Set Pt} (h : MeasurableSet A) :
    P.real A + T.real A / 6 ≤ μ.real A := by
  obtain ⟨D,hd,hp,ht⟩ := H.carrier
  have zp : P.real (A ∩ D) = 0 := by
    rw [measureReal_def,measure_mono_null Set.inter_subset_right hp,ENNReal.toReal_zero]
  have zt : T.real (A \ D) = 0 := by
    rw [measureReal_def,measure_mono_null (Set.diff_subset_compl A D) ht,ENNReal.toReal_zero]
  rw [← measureReal_inter_add_diff (μ := P) hd,zp,zero_add,
    ← measureReal_inter_add_diff (μ := T) hd,zt,add_zero,
    ← measureReal_inter_add_diff (μ := μ) hd,add_comm]
  exact add_le_add (H.interior _ (h.inter hd)) (H.exterior _ (h.diff hd))

/-- The unspent global deficit bounds every local surplus, even if
tightness has only given an upper bound on the total energy mass. -/
theorem residual (H : Charges μ P T) (he : μ.real Set.univ ≤ e)
    (geom : σ ≤ P.real Set.univ + M * T.real Set.univ / 12)
    {A : Set Pt} (h : MeasurableSet A) :
    0 ≤ μ.real A - P.real A - T.real A/6 ∧
    μ.real A - P.real A - T.real A/6 + (2-M)*T.real Set.univ/12 ≤ e-σ := by
  have hh := add_charges H h.compl
  rw [measureReal_compl h,measureReal_compl h,measureReal_compl h] at hh
  constructor
  · linarith only [add_charges H h]
  · linarith only [hh,he,geom]

theorem sharp_margin {p t : ℝ} (ht : 0 ≤ t) (hM : M ≤ 7179/5000)
    (atom : p + t/6 ≤ e) (geom : σ ≤ p + M*t/12) :
    σ + (2821/60000)*t ≤ e := by
  linarith only [atom,geom,mul_le_mul_of_nonneg_right hM ht]

theorem zero_gap {p t : ℝ} (ht : 0 ≤ t) (hM : M < 2)
    (atom : p + t/6 ≤ e) (geom : σ ≤ p + M*t/12) (h : e ≤ σ) :
    t = 0 ∧ p = σ ∧ e = σ := by
  have hz : t = 0 := by
    by_contra hn
    linarith only [atom,geom,h,mul_lt_mul_of_pos_right hM (lt_of_le_of_ne ht (Ne.symm hn))]
  rw [hz] at atom geom
  exact ⟨hz,by linarith,by linarith⟩

/-- Equality exhausts the measure, including on all singular sets. -/
theorem saturation (H : Charges μ P T) (he : μ.real Set.univ ≤ e)
    (geom : σ ≤ P.real Set.univ + M * T.real Set.univ / 12)
    (hM : M < 2) (h : e ≤ σ) : μ = P ∧ T = 0 ∧ e = σ := by
  obtain ⟨ht,hp,heq⟩ := zero_gap measureReal_nonneg hM
    ((add_charges H MeasurableSet.univ).trans he) geom h
  refine ⟨Measure.ext fun A ha => ?_,Measure.ext fun A _ => ?_,heq⟩
  · apply (ENNReal.toReal_eq_toReal (measure_ne_top μ A) (measure_ne_top P A)).mp
    change μ.real A = P.real A
    have hh := H.exterior Aᶜ ha.compl
    rw [measureReal_compl ha,measureReal_compl ha] at hh
    linarith only [hh,H.exterior A ha,hp,he,h]
  · rw [Measure.coe_zero,Pi.zero_apply]
    apply (ENNReal.toReal_eq_toReal (measure_ne_top T A) ENNReal.zero_ne_top).mp
    rw [ENNReal.toReal_zero]
    exact le_antisymm ((measureReal_mono (μ := T) (Set.subset_univ A)).trans ht.le)
      measureReal_nonneg

/-- Transfer two estimates to the selected exterior measure.
CapCountComplete proves the bounds directly on every aligned limit. -/
theorem density_at_equality (H : Charges μ P T) (he : μ.real Set.univ ≤ e)
    (geom : σ ≤ P.real Set.univ + M * T.real Set.univ / 12)
    (hM : M < 2) (h : e ≤ σ) {ℓ Λ : Measure Pt} [IsFiniteMeasure ℓ] [IsFiniteMeasure Λ]
    {γ : ℝ} (hg : 0 < γ)
    (lower : ∀ A, MeasurableSet A → ℓ.real A ≤ 1.02 * Λ.real A)
    (upper : ∀ A, MeasurableSet A → γ * Λ.real A ≤ μ.real A)
    {A : Set Pt} (ha : MeasurableSet A) :
    50/51 * ℓ.real A ≤ Λ.real A ∧ Λ.real A ≤ P.real A / γ := by
  have eq := (saturation H he geom hM h).1
  rw [← eq]
  exact ⟨by linarith only [lower A ha],(le_div_iff₀ hg).mpr (by linarith only [upper A ha])⟩

end PlanarLJ.Cap
