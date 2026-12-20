import CapCompactLow
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open scoped ContDiff Convolution

namespace Smooth

variable {K : Set Pt} {z g v : Pt → ℝ} {C η θ : ℝ}

theorem dual_low (h : Sample K z) (hg : Sample K g) (hv : Sample K v) (i : ℕ) :
    |dual z (low i g) - dual z (low i v)| ≤ separation (low i g) (low i v) := by
  unfold dual separation
  rw [← integral_sub (h.low_pair hg i) (h.low_pair hv i),← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le
    (((hg.low_test i).integrable.sub (hv.low_test i).integrable).abs)
  filter_upwards with x
  rw [← mul_sub,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (h.bound _)

def squareError (f g : Pt → ℝ) := ∫ x, (f x - g x)^2

theorem square_formula (h : Sample K z) (hg : Sample K g) :
    squareError z g = dual z z - dual z g - (dual g z - dual g g) := by
  unfold dual squareError
  rw [← integral_sub (h.prod h) (h.prod hg),← integral_sub (hg.prod h) (hg.prod hg)]
  erw [← integral_sub ((h.prod h).sub (h.prod hg)) ((hg.prod h).sub (hg.prod hg))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.sub_apply]
  ring

theorem square_bound (h : Sample K z) (hg : Sample K g) (hw : Weak z C η)
    (hv : Weak g C θ) (i : ℕ) :
    mass * squareError z g ≤ 2*(rate i K C η + rate i K C θ +
      separation (low i z) (low i g)) := by
  have h₁ := (abs_le.mp (loss_bound h h hw i)).2
  have h₂ := (abs_le.mp (loss_bound h hg hw i)).1
  have h₃ := (abs_le.mp (loss_bound hg h hv i)).1
  have h₄ := (abs_le.mp (loss_bound hg hg hv i)).2
  unfold loss at *
  rw [square_formula h hg]
  linarith only [h₁,h₂,h₃,h₄,(abs_le.mp (dual_low h h hg i)).2,
    (abs_le.mp (dual_low hg h hg i)).1]

theorem separation_small (h : Sample K z) (hg : Sample K g) (δ : ℝ) :
    δ * separation z g ≤ squareError z g + volume.real K * δ^2 := by
  have hi : Integrable (K.indicator fun _ => δ^2) :=
    (integrableOn_const h.compact.measure_lt_top.ne).integrable_indicator h.compact.measurableSet
  have hj : Integrable (fun x => (z x-g x)^2) := by
    simp only [pow_two]
    apply (h.integrable.sub hg.integrable).bdd_mul
      (h.integrable.sub hg.integrable).aestronglyMeasurable
    refine ⟨2,fun x => ?_⟩
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith only [h.bound x,hg.bound x])
  unfold separation squareError
  rw [← integral_const_mul,← smul_eq_mul,← integral_indicator_const _ h.compact.measurableSet,
    ← integral_add hj hi]
  apply integral_mono ((h.integrable.sub hg.integrable).abs.const_mul δ) (hj.add hi)
  intro x
  change δ * |z x - g x| ≤ (z x - g x)^2 + K.indicator (fun _ => δ^2) x
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
    nlinarith only [sq_nonneg (δ - |z x - g x|),sq_abs (z x - g x),
      sq_nonneg δ,sq_nonneg (z x - g x)]
  have ha : z x = 0 := of_not_not fun hn => hx (h.inside hn)
  have hb : g x = 0 := of_not_not fun hn => hx (hg.inside hn)
  simp [ha,hb,hx]

end Smooth

end PlanarLJ.Cap
