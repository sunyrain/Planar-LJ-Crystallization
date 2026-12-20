import CapPairTest
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open scoped ContDiff Convolution

namespace Smooth

/-- Dual estimate furnished by the two fitted covectors. C bounds the
measure part and η the L² cost of the residual. -/
structure Weak (z : Pt → ℝ) (C η : ℝ) : Prop where
  price : 0 ≤ C
  error : 0 ≤ η
  test : ∀ f g : Pt → ℝ, Test f → Test g → ∀ R : ℝ, (∀ x, |f x| + |g x| ≤ R) →
    |∫ x, z x * divergence f g x| ≤ C*R + η*Real.sqrt (∫ x, density f g x)

def dual (z g : Pt → ℝ) := ∫ x, z x * g x

def low (i : ℕ) (g : Pt → ℝ) := mix g (bump (step i))

def loss (i : ℕ) (z g : Pt → ℝ) := mass * dual z g - dual z (low i g)

def rate (i : ℕ) (K : Set Pt) (C η : ℝ) :=
  C * (step i * (budget e₁ + budget e₂)) + η * Real.sqrt (areaBudget K)

variable {K : Set Pt} {z g : Pt → ℝ} {C η : ℝ} {k i : ℕ}

theorem Sample.low_test (h : Sample K z) (i : ℕ) : Test (low i z) :=
  h.mix_test (bump_test (step_pos _))

theorem Sample.bounded (h : Sample K z) : ∀ x, ‖z x‖ ≤ 1 := by
  simpa only [Real.norm_eq_abs] using h.bound

theorem Sample.low_pair (h : Sample K z) (hg : Sample K g) (i : ℕ) :
    Integrable (fun x => z x * low i g x) :=
  (hg.low_test i).integrable.bdd_mul h.integrable.aestronglyMeasurable ⟨1,h.bounded⟩

theorem Sample.prod (h : Sample K z) (hg : Sample K g) : Integrable (fun x => z x * g x) :=
  hg.integrable.bdd_mul h.integrable.aestronglyMeasurable ⟨1,h.bounded⟩

theorem Sample.dual_limit (h : Sample K z) (hg : Sample K g) :
    Tendsto (fun k => dual z (low k g)) atTop (𝓝 (mass * dual z g)) := by
  unfold dual
  rw [← integral_const_mul]
  apply tendsto_integral_of_dominated_convergence (fun x => |z x| * mass)
    (fun k => (h.low_pair hg k).aestronglyMeasurable) (h.integrable.abs.mul_const mass)
  · intro k
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hg.mix_mass (step_pos k) x) (abs_nonneg _)
  filter_upwards [hg.mix_limit] with x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [hx] with k hk
  rw [low,hk]
  ring

/-- Uniform bound through any finite number of dyadic scales. -/
theorem weak_pair (h : Sample K z) (hg : Sample K g) (hw : Weak z C η) (hik : i ≤ k) :
    |dual z (low k g) - dual z (low i g)| ≤ rate i K C η := by
  let f := fun u => mix g (field (step k) (step i) u)
  have hf (u) : Test (f u) := hg.mix_test (field_test (step_pos k) (step_pos i) u)
  have hsup (x : Pt) : |f e₁ x| + |f e₂ x| ≤ step i * (budget e₁ + budget e₂) := by
    rw [mul_add]
    exact add_le_add (hg.mix_small hik _ _) (hg.mix_small hik _ _)
  have he := (hw.test _ _ (hf e₁) (hf e₂) _ hsup).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hg.cost i k)) hw.error))
  unfold f at he
  simp_rw [hg.mix_div (step_pos k) (step_pos i),mul_sub] at he
  erw [integral_sub (h.low_pair hg k) (h.low_pair hg i)] at he
  exact he

theorem loss_bound (h : Sample K z) (hg : Sample K g) (hw : Weak z C η) (i : ℕ) :
    |loss i z g| ≤ rate i K C η :=
  le_of_tendsto ((h.dual_limit hg).sub_const (dual z (low i g))).abs
    ((eventually_ge_atTop i).mono fun _ hki => weak_pair h hg hw hki)

end Smooth

end PlanarLJ.Cap
