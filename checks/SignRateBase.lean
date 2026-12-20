import SignModel
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {B : Bulk ℝ} {k t s : ℝ}

theorem atom_abs (flip : Bool) (β k t : ℝ) (j : ℕ) (s : ℝ) :
    ‖wAtom flip β k t j s‖ = ‖wAmp flip β k t‖*‖wRate flip β k t‖^j *
      Real.exp ((wRate flip β k t).re*s) := by
  rw [wAtom,jetAtom,norm_mul,norm_mul,norm_pow,Complex.norm_exp,Complex.re_mul_ofReal,mul_assoc]

theorem atom_major (flip : Bool) (β k t : ℝ) {a l d : ℝ}
    (ha : ‖wAmp flip β k t‖ ≤ a) (hl : ‖wRate flip β k t‖ ≤ l)
    (hd : (wRate flip β k t).re ≤ d) (j : ℕ) (hs : 0 ≤ s) :
    ‖wAtom flip β k t j s‖ ≤ a*l^j * Real.exp (d*s) := by
  rw [atom_abs]
  have h₁ := (norm_nonneg _).trans ha
  have h₂ := (norm_nonneg _).trans hl
  gcongr

theorem direct_rate (β k t : ℝ) :
    ‖wRate false β k t‖^2 = Real.pi^2*((0.34-k)^2+t^2) ∧
    (wRate false β k t).re = Real.pi*(0.34-k) := by
  simp only [wRate,Bool.false_eq_true,if_false,norm_mul,mul_pow,
    Complex.norm_of_nonneg Real.pi_pos.le,Complex.sq_norm,Complex.normSq_apply,
    Complex.re_ofReal_mul]
  simp
  ring

theorem dual_rate (hb : B.correct) (k t : ℝ) :
    ‖wAmp true B.b k t‖^2 = X B.b k t ∧
    ‖wRate true B.b k t‖^2 = slopeSq B.b k 0.34 t ∧
    (wRate true B.b k t).re = drift B.b k 0.34 t :=
  ⟨amp_sq hb.1 _ _, rate_sq hb _ _ _,weighted_re _ _ _ _⟩

theorem X_range (hb : B.correct) (hk : 0 < k) (ht : |t| ≤ 5/6) :
    1/(3/4*(k^2+(5/6)^2)) ≤ X B.b k t ∧ X B.b k t ≤ 1/(3/4*k^2) := by
  have hc : B.b^2 = 3/4 := by nlinarith [hb.2.1]
  have h₁ := X_anti hb.1 hk (show |t| ≤ |(5/6:ℝ)| by rw [abs_of_pos (by norm_num : (0:ℝ)<5/6)]; exact ht)
  have h₂ := X_anti hb.1 hk (show |(0:ℝ)| ≤ |t| by simp)
  simpa only [X,hc,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] using And.intro h₁ h₂

theorem rate_pi : (3.1415 : ℝ) ≤ Real.pi ∧ Real.pi^2 ≤ 9.87 := by
  constructor
  · linarith [Real.pi_gt_d20]
  exact (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2).trans (by norm_num)

theorem direct_caps (β : ℝ) (ht : |t| ≤ 5/6) :
    (‖wRate false β 0.34 t‖ ≤ 2.62 ∧ (wRate false β 0.34 t).re ≤ 0) ∧
    (‖wRate false β 0.54 t‖ ≤ 2.7 ∧ (wRate false β 0.54 t).re ≤ -0.628) := by
  have ht' := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ) ≤ 5/6)).mpr ht
  rw [sq_abs] at ht'
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2.62),
      (direct_rate _ _ _).1,(direct_rate _ _ _).2]
    refine ⟨(mul_le_mul rate_pi.2 (add_le_add_left ht' _)
      (by positivity) (by norm_num)).trans (by norm_num),by norm_num⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2.7),
      (direct_rate _ _ _).1,(direct_rate _ _ _).2]
  refine ⟨(mul_le_mul rate_pi.2 (add_le_add_left ht' _)
    (by positivity) (by norm_num)).trans (by norm_num),by linarith [rate_pi.1]⟩

theorem slow_dual_caps (hb : B.correct) (ht : |t| ≤ 5/6) :
    ‖wAmp true B.b 0.34 t‖ ≤ 4 ∧ ‖wRate true B.b 0.34 t‖ ≤ 14 ∧
    (wRate true B.b 0.34 t).re ≤ -0.6 := by
  obtain ⟨hl,hu⟩ := X_range hb (by norm_num : (0:ℝ) < 0.34) ht
  obtain ⟨ha,hm,hd⟩ := dual_rate hb 0.34 t
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4),ha,
    ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 14),hm,hd,slopeSq,drift]
  refine ⟨by linarith,?_,?_⟩
  · nlinarith [rate_pi.2,mul_le_mul_of_nonneg_left hu (sq_nonneg Real.pi)]
  nlinarith [rate_pi.1,mul_le_mul_of_nonneg_left hl Real.pi_pos.le]

theorem fast_dual_caps (hb : B.correct) (ht : |t| ≤ 5/6) :
    ‖wAmp true B.b 0.54 t‖ ≤ 2.14 ∧ ‖wRate true B.b 0.54 t‖ ≤ 6.7 ∧
    (wRate true B.b 0.54 t).re ≤ -1.22 := by
  obtain ⟨hl,hu⟩ := X_range hb (by norm_num : (0:ℝ) < 0.54) ht
  obtain ⟨ha,hm,hd⟩ := dual_rate hb 0.54 t
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2.14),ha,
    ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 6.7),hm,hd,slopeSq,drift]
  refine ⟨by linarith,?_,?_⟩
  · nlinarith [rate_pi.2,mul_le_mul_of_nonneg_left hu (sq_nonneg Real.pi)]
  nlinarith [rate_pi.1,mul_le_mul_of_nonneg_left hl Real.pi_pos.le]

end Interpolation

end PlanarLJ.Spectral
