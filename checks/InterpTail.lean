import InterpLocal
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable (W : Basis) (n : ℤ)

def hit (u : ℕ → ℝ) := ∑' i, if W.n i = (n:ℝ) then u i else 0

def here (s : ℝ) := (hit W n W.c + (s-n)*hit W n W.l)*cardinal n s

def keep (s : ℝ) (i : ℕ) : ℂ :=
  if W.n i = (n:ℝ) then ↑((W.c i + (s-n)*W.l i)*cardinal n s) else 0

theorem hit_sum {u : ℕ → ℝ} (hu : Summable (fun i => |u i|)) :
    HasSum (fun i => if W.n i = (n:ℝ) then u i else 0) (hit W n u) := by
  exact (hu.of_abs.indicator {i | W.n i = (n:ℝ)}).hasSum

theorem keep_sum (s : ℝ) : HasSum (keep W n s) (↑(here W n s) : ℂ) := by
  have h := ((hit_sum W n W.hc).add ((hit_sum W n W.hl).mul_left (s-n))).mul_right
    (cardinal n s)
  apply (Complex.ofRealCLM.hasSum h).congr_fun
  intro i
  by_cases hi : W.n i = (n:ℝ) <;> simp [keep,hi]

def weight (i : ℕ) := 2*|W.l i| + 4*|W.c i|

theorem weight_sum : Summable (weight W) :=
  (W.hl.mul_left 2).add (W.hc.mul_left 4)

variable {n}

theorem far {s : ℝ} (i : ℕ) (hs : 1/2 ≤ |s-W.n i|) :
    ‖W.data.remainder s i‖ ≤ weight W i * principal s := by
  have hp := principal_nonneg s
  have ht : 0 < |s-W.n i| := by linarith
  have h1 : principal s / |s-W.n i| ≤ 2 * principal s := by
    rw [div_le_iff₀ ht]
    nlinarith
  have h2 : principal s / |s-W.n i|^2 ≤ 4 * principal s := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hs 2) hp]
  rw [W.off_node i (sub_ne_zero.mp (abs_pos.mp ht))]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  unfold weight
  linarith only [mul_le_mul_of_nonneg_left h1 (abs_nonneg (W.l i)),
    mul_le_mul_of_nonneg_left h2 (abs_nonneg (W.c i))]

theorem isolate (hm : Mark n) {s : ℝ} (hs : |s-n| < 1/2) (hn : s ≠ n) (i : ℕ) :
    ‖W.data.remainder s i - keep W n s i‖ ≤ weight W i * principal s := by
  by_cases hi : W.n i = (n:ℝ)
  · have he : W.data.remainder s i = keep W n s i := by
      rw [W.off_node i (by rwa [hi]),keep,if_pos hi,hi,cardinal_eq hm hn]
      have hd : (s:ℂ) - (↑n:ℂ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast hn)
      push_cast
      field_simp
      ring
    rw [he,sub_self,norm_zero]
    exact mul_nonneg (by unfold weight; positivity) (principal_nonneg s)
  · rw [keep,if_neg hi,sub_zero]
    apply far
    obtain ⟨m,he,_⟩ := W.node i
    rw [he] at hi ⊢
    exact separated (by intro e; subst m; contradiction) hs

/-- The full series, including arbitrarily many hits at the same node.
Only absolute summability of the two coefficient lists is used. -/
theorem remainder_bound (hm : Mark n) {s : ℝ} (hs : |s-n| < 1/2) (hn : s ≠ n) :
    ‖(∑' i, W.data.remainder s i) - ↑(here W n s)‖ ≤
      (∑' i, weight W i) * principal s := by
  let E := fun i => W.data.remainder s i - keep W n s i
  have hg := (weight_sum W).mul_right (principal s)
  have hi : Summable E := hg.of_norm_bounded (isolate W hm hs hn)
  have hv : HasSum (W.data.remainder s) ((∑' i, E i) + ↑(here W n s)) :=
    (hi.hasSum.add (keep_sum W n s)).congr_fun (fun i => (sub_add_cancel _ _).symm)
  rw [hv.tsum_eq,add_sub_cancel_right,← (weight_sum W).tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hi.norm).trans (hi.norm.tsum_le_tsum (isolate W hm hs hn) hg)

end Interpolation

end PlanarLJ.Spectral
