import GaussPair
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

/-- The amplitude may contain atoms or a continuous part. It includes 12d₀.
Only an L¹ norm, the two damping bounds and the bandwidth are used. -/
structure Frequencies where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [sf : SFinite μ]
  a : Ω → ℂ
  k : Ω → ℝ
  y : Ω → ℝ
  ma : Measurable a
  meas_k : Measurable k
  my : Measurable y
  int : Integrable a μ
  band : ∀ᵐ x ∂μ, 0.34 ≤ k x ∧ k x ≤ 0.54 ∧ |y x| ≤ 5/6

attribute [instance] Frequencies.space Frequencies.sf
namespace Frequencies
variable (F : Frequencies)

def param (x : F.Ω) : ℂ := F.k x - Complex.I * F.y x
def U := values F.μ F.a F.param
def V (b : ℝ) := values F.μ (dualAmp b F.a F.param) (partner b ∘ F.param)

theorem param_re (x : F.Ω) : (F.param x).re = F.k x := by simp [param]
theorem param_bound : ∀ᵐ x ∂F.μ, 0.34 ≤ (F.param x).re ∧ ‖F.param x‖ ≤ 2 := by
  filter_upwards [F.band] with x hx
  rw [param_re]
  refine ⟨hx.1,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  have hi : (F.param x).im = -F.y x := by simp [param]
  rw [hi,abs_neg,param_re,abs_of_pos (by linarith [hx.1])]
  linarith [hx.2.1,hx.2.2]

theorem admissible : Admissible F.μ F.a F.param := by
  have hk := F.meas_k
  have hy := F.my
  have ma := F.ma
  have hz : Measurable F.param := by unfold param; fun_prop
  refine ⟨ma,hz,?_,F.int,?_⟩
  · filter_upwards [F.param_bound] with x hx
    linarith [hx.1]
  apply (F.int.norm.div_const 0.34).mono' (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards [F.param_bound] with x hx
  have hp : 0 < (F.param x).re := by linarith [hx.1]
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (norm_nonneg _) hp.le)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hx.1

theorem sector : Sector F.μ F.param := by
  refine ⟨6,?_⟩
  filter_upwards [F.param_bound] with x hx
  linarith [hx.1,hx.2]

theorem pair {B : Bulk ℝ} (hb : B.correct) : TransformPair B.b F.U (F.V B.b) :=
  F.admissible.pair F.sector hb

theorem reverse {B : Bulk ℝ} (hb : B.correct) : TransformPair B.b (F.V B.b) F.U :=
  F.admissible.reverse F.sector hb

end Frequencies

end PlanarLJ.Spectral
