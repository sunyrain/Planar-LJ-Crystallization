import CapKnotMass
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Knothe
open Smooth Quant Slice

variable {E K : Set Pt} {g l : ℝ → ℝ} {a b τ : ℝ} {w : Pt → ℝ}

def targetWidth (E : Set Pt) (g : ℝ → ℝ) (a b τ y : ℝ) :=
  g (move (density E τ) g a b y)


theorem horizontal_eq (ht : 0 < τ) {p : Pt} (hp : p ∈ E) :
    horizontal E (targetWidth E g a b τ) p =
      τ^2 / speed (density E τ) g a b p.2 := by
  rw [horizontal,row,Set.indicator_of_mem (show p.1 ∈ fiber E p.2 from hp),
    mul_one,speed,density,div_div_eq_mul_div,
    mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')]
  rfl

theorem gap_eq (ht : 0 < τ) {p : Pt} (hp : p ∈ E) :
    gap E g a b τ p =
      speed (density E τ) g a b p.2 + horizontal E (targetWidth E g a b τ) p - 2*τ := by
  rw [horizontal_eq ht hp]
  rfl


theorem gap_square {p : Pt} (hp : 0 < speed (density E τ) g a b p.2) :
    gap E g a b τ p =
      (speed (density E τ) g a b p.2 - τ)^2 / speed (density E τ) g a b p.2 := by
  unfold gap
  dsimp only
  field_simp
  ring

namespace Goal
variable (hg : Goal K g l a b)
include hg

theorem width_bound (E : Set Pt) (τ : ℝ) :
    ∃ C, ∀ y, |targetWidth E g a b τ y| ≤ C := by
  obtain ⟨C,hC⟩ := hg.bounded.exists_norm_le
  refine ⟨C+C,fun y => ?_⟩
  let u := move (density E τ) g a b y
  have hu := hg.target.move_mem (density E τ) y
  have h (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : |l u + g u*t| ≤ C :=
    (norm_fst_le (l u + g u*t,u)).trans (hC _ (hg.along _ hu t ht))
  have h₀ := h 0 (by simp)
  have h₁ := h 1 (by simp)
  rw [show targetWidth E g a b τ y = (l u + g u*1) - (l u + g u*0) by
    change g u = _
    ring]
  exact (abs_sub _ _).trans (add_le_add h₁ h₀)

variable (hf : Source E)
include hf

theorem width_meas (τ : ℝ) : Measurable (targetWidth E g a b τ) :=
  hg.meas.comp (hg.target.move_continuous (hf.scaled τ)).measurable

theorem horizontal_integrable (τ : ℝ) :
    Integrable (horizontal E (targetWidth E g a b τ)) :=
  hf.horizontal_integrable (hg.width_meas hf τ) (hg.width_bound E τ)

theorem speed_meas (τ : ℝ) : Measurable (speed (density E τ) g a b) :=
  (measurable_const.mul (width_measurable hf.meas)).div (hg.width_meas hf τ)

variable (he : (∫ t, g t) = τ^2 * volume.real E)
include he

theorem vertical_integrable : Integrable (speed (density E τ) g a b) :=
  hg.target.speed_integrable (hf.scaled τ) (hf.scaled_eq he)

theorem speed_nonneg : ∀ᵐ y, 0 ≤ speed (density E τ) g a b y := by
  filter_upwards [(hf.scaled τ).nonneg,
    hg.target.ae_move_deriv (hf.scaled τ) (hf.scaled_eq he)] with y hy hd
  rcases hy.eq_or_lt with h|h
  · simp [speed,← h]
  exact div_nonneg h.le (hd h).2.1.le

variable (ht : 0 < τ)
include ht

theorem speed_pos : ∀ᵐ p ∂volume.restrict E, 0 < speed (density E τ) g a b p.2 := by
  apply hf.ae_snd (P:=fun y => 0 < speed (density E τ) g a b y)
  filter_upwards [hg.target.ae_move_deriv (hf.scaled τ) (hf.scaled_eq he)] with y hd hy
  have hp : 0 < density E τ y := mul_pos (pow_pos ht _) hy
  exact div_pos hp (hd hp).2.1

theorem gap_integrable : IntegrableOn (gap E g a b τ) E := by
  have hi := column_on (hg.vertical_integrable hf he) hf.meas hf.bounded
  have hc : IntegrableOn (fun _ => 2*τ) E := integrableOn_const hf.bounded.measure_lt_top.ne
  refine IntegrableOn.congr_fun ((hi.add (hg.horizontal_integrable hf τ).integrableOn).sub hc)
    (fun _ hp => (gap_eq ht hp).symm) hf.meas

theorem gap_nonneg : ∀ᵐ p ∂volume.restrict E, 0 ≤ gap E g a b τ p := by
  filter_upwards [hg.speed_pos hf he ht] with p hp
  rw [gap_square hp]
  exact div_nonneg (sq_nonneg _) hp.le

theorem gap_zero_iff : (∀ᵐ p ∂volume.restrict E, gap E g a b τ p = 0) ↔
    ∀ᵐ y, 0 < width E y → speed (density E τ) g a b y = τ := by
  rw [← hf.ae_snd_iff (measurableSet_eq_fun (hg.speed_meas hf τ) measurable_const)]
  constructor
  · intro h
    filter_upwards [h,hg.speed_pos hf he ht] with p hx hp
    rw [gap_square hp] at hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hx).resolve_right hp.ne'))
  intro h
  filter_upwards [h,hg.speed_pos hf he ht] with p hx hp
  rw [gap_square hp,hx,sub_self,zero_pow (by decide +kernel),zero_div]

end Goal

end PlanarLJ.Cap.Knothe
