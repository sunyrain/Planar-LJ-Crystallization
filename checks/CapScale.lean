import CapVector
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open scoped ContDiff Convolution

namespace Smooth

variable {a : ℝ}

def step (i : ℕ) : ℝ := (1/2:ℝ)^i

theorem step_pos (i : ℕ) : 0 < step i := by unfold step; positivity

theorem step_succ (i : ℕ) : step (i+1) = step i / 2 := by
  rw [step,step,pow_succ]
  ring

theorem step_zero : Tendsto step atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def budget (u : Pt) := 2 * ∫ x, |field (1/2) 1 u x|

theorem budget_nonneg (u : Pt) : 0 ≤ budget u :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)

theorem field_scale (ht : 0 < a) (u x : Pt) :
    field (a/2) a u x = a⁻¹ * field (1/2) 1 u (a⁻¹ • x) := by
  have hq : radiusSq (a⁻¹ • x) = radiusSq x / a^2 := by
    rw [sq_scale,inv_pow,← div_eq_inv_mul]
  have hd : dot u (a⁻¹ • x) = a⁻¹ * dot u x := by
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [field,field,hq,hd]
  unfold slope
  rw [one_pow,div_one,div_div,show a^2 * (1/2:ℝ)^2 = (a/2)^2 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

theorem field_step (i : ℕ) (u : Pt) :
    (∫ x, |field (step (i+1)) (step i) u x|) = (step i - step (i+1)) * budget u := by
  have hp := step_pos i
  have hrk : Module.finrank ℝ Pt = 2 := by simp [Pt,Module.finrank_prod]
  rw [step_succ,budget]
  simp_rw [field_scale hp u,abs_mul,abs_of_pos (inv_pos.mpr hp)]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
    (fun x => |field (1/2) 1 u x|) _ (hR := inv_nonneg.mpr hp.le),hrk,inv_pow,inv_inv,smul_eq_mul]
  field_simp
  ring

theorem field_norm {i k : ℕ} (h : i ≤ k) (u : Pt) :
    (∫ x, |field (step k) (step i) u x|) ≤ (step i - step k) * budget u := by
  induction k, h using Nat.le_induction with
  | base => simp [field]
  | succ k _ ih =>
    have h₁ := (field_test (step_pos (k+1)) (step_pos k) u).integrable.abs
    have h₂ := (field_test (step_pos k) (step_pos i) u).integrable.abs
    have h₃ := (field_test (step_pos (k+1)) (step_pos i) u).integrable.abs
    have hh := integral_mono h₃ (h₁.add h₂) (fun x => by
      rw [Pi.add_apply,show field (step (k+1)) (step i) u x =
        field (step (k+1)) (step k) u x + field (step k) (step i) u x by
          unfold field; ring]
      exact abs_add_le _ _)
    rw [integral_add' h₁ h₂,field_step] at hh
    linarith only [hh,ih]

end Smooth

end PlanarLJ.Cap
