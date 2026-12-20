import GaussReal
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

def Cubic (H : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → |H s| *s^3 ≤ C

theorem Cubic.add {H K : ℝ → ℝ} (h : Cubic H) (k : Cubic K) : Cubic (H+K) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := k
  refine ⟨A+B,add_nonneg hA hB,fun s hs => ?_⟩
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hs.le 3)).trans
  rw [add_mul]
  exact add_le_add (ha s hs) (hb s hs)

theorem atom_decay {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : c ≤ z.re)
    {s : ℝ} (hs : 0 < s) : ‖atom z s‖*s^3 ≤ 6/(Real.pi*c)^3 := by
  have he := Real.pow_div_factorial_le_exp (Real.pi*c*s) (by positivity) 3
  norm_num [Nat.factorial] at he
  rw [atom_norm,neg_mul,neg_mul,Real.exp_neg]
  apply (mul_le_mul_of_nonneg_right (inv_anti₀ (Real.exp_pos _)
    (Real.exp_monotone (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz
      Real.pi_pos.le) hs.le))) (pow_nonneg hs.le 3)).trans
  rw [inv_mul_eq_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith only [he]

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {a z : α → ℂ}

theorem scaled_estimate (h : Admissible μ a z) {s : ℝ} (hs : 0 < s)
    (g : α → ℝ) (hg : Integrable g μ)
    (hbound : ∀ᵐ x ∂μ, ‖a x‖ * (‖atom (z x) s‖ * s^3) ≤ g x) :
    |(mix μ a z s).re| *s^3 ≤ ∫ x, g x ∂μ := by
  have hu := (Complex.abs_re_le_norm (mix μ a z s)).trans
    (norm_integral_le_integral_norm _)
  refine (mul_le_mul_of_nonneg_right hu (pow_nonneg hs.le 3)).trans ?_
  rw [← integral_mul_const]
  apply integral_mono_ae ((h.at_s hs.le).norm.mul_const _) hg
  simpa only [norm_mul,mul_assoc] using hbound

theorem Admissible.decay (h : Admissible μ a z) {c : ℝ} (hc : 0 < c)
    (hz : ∀ᵐ x ∂μ, c ≤ (z x).re) : Cubic (values μ a z) := by
  let g := fun x => ‖a x‖*(6/(Real.pi*c)^3)
  refine ⟨∫ x, g x ∂μ,integral_nonneg (fun _ => by unfold g; positivity),fun s hs => ?_⟩
  apply scaled_estimate h hs g (h.mass.norm.mul_const _)
  filter_upwards [hz] with x hx
  exact mul_le_mul_of_nonneg_left (atom_decay hc hx hs) (norm_nonneg _)

end PlanarLJ.Spectral
