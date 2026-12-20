import InterpTail
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable (W : Basis) {n : ℤ}

theorem atom_real (k s : ℝ) : atom k s = ↑(damp k s) := by
  simp [atom,damp,Complex.ofReal_exp]

private theorem wave_error (s x y p z M : ℝ) (R : ℂ) (h0 : 0 ≤ p) (hp : 0 ≤ s)
    (hr : ‖R - ↑y‖ ≤ M*p) :
    |(atom ↑(0.54:ℝ) s * ↑x + atom ↑(0.34:ℝ) s * (↑z * (p:ℂ) + R)).re -
      (damp 0.54 s * x + damp 0.34 s * y)| ≤ (|z| + M)*p := by
  have hh := (Complex.abs_re_le_norm (R-(y:ℂ))).trans hr
  rw [Complex.sub_re,Complex.ofReal_re] at hh
  have h1 : |damp 0.34 s| ≤ 1 := by
    rw [damp,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff,neg_mul,neg_mul]
    exact neg_nonpos.mpr (by positivity)
  simp only [atom_real,Complex.add_re,Complex.re_ofReal_mul,Complex.ofReal_re]
  rw [add_sub_add_left_eq_sub,← mul_sub,add_sub_assoc,abs_mul,add_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) h1).trans
  exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul,abs_of_nonneg h0]) hh)

theorem compare_wave (hm : Mark n) {s : ℝ} (hs : |s-n| < 1/2) (hn : s ≠ n) (hp : 0 ≤ s) :
    |W.band.U s - (damp 0.54 s*fastPart W.x W.y s + damp 0.34 s*here W n s)| ≤
    (|W.p| + ∑' i, weight W i)*principal s := by
  rw [W.wave_sum hp]
  exact wave_error s (fastPart W.x W.y s) (here W n s) (principal s) W.p
    (∑' i, weight W i) (∑' i, W.data.remainder s i) (principal_nonneg s) hp
      (remainder_bound W hm hs hn)

theorem cont_band (F : Frequencies) {s : ℝ} (hs : 0 < s) : ContinuousAt F.U s := by
  have hc : Continuous (fun t : ℝ => (radial F.U ↑(Real.sqrt t)).re) :=
    Complex.continuous_re.comp
      (F.admissible.radial_cont.comp (Complex.continuous_ofReal.comp Real.continuous_sqrt))
  apply hc.continuousAt.congr
  filter_upwards [le_mem_nhds hs] with t ht
  simp [radial,norm2,dot,Real.mul_self_sqrt ht]

theorem direct_data (hm : Mark n) (hp : 0 < (n:ℝ)) :
    DataAt n W.band.U
      (damp 0.54 n * W.x (n%36) + damp 0.34 n * hit W n W.c)
      (damp 0.54 n * (W.y (n%36)-Real.pi*0.54*W.x (n%36)) +
        damp 0.34 n * (hit W n W.l-Real.pi*0.34*hit W n W.c)) := by
  apply absorb (C := |W.p| + ∑' i, weight W i) hm (cont_band _ hp)
    (((fast_part_data hm W.x W.y).damped 0.54).add
      ((cardinal_data n (hit W n W.c) (hit W n W.l)).damped 0.34))
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ s in 𝓝 (n:ℝ), 0 ≤ s from le_mem_nhds hp).filter_mono nhdsWithin_le_nhds,
    (show ∀ᶠ s in 𝓝 (n:ℝ), dist s (n:ℝ) < 1/2 from Metric.ball_mem_nhds (n:ℝ) (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with s hn hs ht
  rw [Real.dist_eq] at ht
  exact compare_wave W hm ht hn hs

theorem read_direct (hm : Mark n) (hp : 0 < (n:ℝ)) (v : ℝ) (d : Bool) :
    sample n v W.band.U d =
      transport n 0.54 v (W.x (n%36)) (W.y (n%36)) d +
      transport n 0.34 v (hit W n W.c) (hit W n W.l) d := by
  have hf := (fast_part_data hm W.x W.y)
  have hr := cardinal_data n (hit W n W.c) (hit W n W.l)
  rw [← hf.read,← hr.read,← sample_add v d (hf.damped 0.54).slope.differentiableAt
    (hr.damped 0.34).slope.differentiableAt,(direct_data W hm hp).measured,
    ((hf.damped 0.54).add (hr.damped 0.34)).measured]

end Interpolation

end PlanarLJ.Spectral
