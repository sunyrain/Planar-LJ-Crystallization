import SignRateBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {B : Bulk ℝ} {s t : ℝ} {j : ℕ}

private theorem pay_growth {a A x : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A)
    (h : a^2 ≤ A^2*(1+0.75*x)) : a ≤ A * Real.exp (0.375*x) := by
  rw [← sq_le_sq₀ ha (by positivity),mul_pow,← Real.exp_nat_mul,Nat.cast_ofNat]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
  linarith only [Real.add_one_le_exp (2*(0.375*x))]

/-- The largest transformed amplitude and the weakest damping occur
at different frequencies. Charge the growth of one amplitude and at
most two rates to the extra damping above X=1.35. -/
theorem long_fast (hb : B.correct) (ht : |t| ≤ 5/6) (hs : 0.7 ≤ s) (hj : j ≤ 2) :
    ‖wAtom true B.b 0.54 t j s‖ ≤ 1.3*4^j*Real.exp (-1.22*s) := by
  let x := X B.b 0.54 t - 1.35
  have hq : X B.b 0.54 t = 1.35+x := by unfold x; ring
  have hx : 0 ≤ x := by
    have hh := (X_range hb (by norm_num : (0:ℝ)<0.54) ht).1
    unfold x
    linarith
  obtain ⟨ha,hl,hd⟩ := dual_rate hb 0.54 t
  rw [hq] at ha
  rw [slopeSq,hq] at hl
  rw [drift,hq] at hd
  have h₁ : ‖wAmp true B.b 0.54 t‖ ≤ 1.3*Real.exp (0.375*x) :=
    pay_growth (norm_nonneg _) (by norm_num) (by linarith only [ha,hx])
  have h₂ : ‖wRate true B.b 0.54 t‖ ≤ 4*Real.exp (0.375*x) := by
    apply pay_growth (norm_nonneg _) (by norm_num)
    linarith only [hl,rate_pi.2,mul_le_mul_of_nonneg_right rate_pi.2 hx,hx]
  have h₃ : (wRate true B.b 0.54 t).re ≤ -1.22-1.65*x := by
    linarith only [hd,rate_pi.1,mul_le_mul_of_nonneg_right rate_pi.1 hx,hx]
  apply (atom_major _ _ _ _ h₁ h₂ h₃ j (by linarith : 0 ≤ s)).trans
  rw [mul_pow,← Real.exp_nat_mul,show ∀ a b c d e : ℝ, a*b*(c*d)*e = a*c*(b*d*e) by
    intros; ring,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast hj
  linarith only [mul_le_mul_of_nonneg_right hj' hx,mul_le_mul_of_nonneg_right hs hx,hx]

theorem fast_price_band (hb : B.correct) (flip : Bool) (hs : 0 ≤ s)
    (hj : j ≤ 2) (ht : |t| ≤ 5/6) :
    ‖wAtom flip B.b 0.54 t j s‖ ≤ fastPrice flip s j := by
  cases flip
  · obtain ⟨hl,hd⟩ := (direct_caps B.b ht).2
    have ha : ‖wAmp false B.b 0.54 t‖ ≤ 1 := by simp [wAmp]
    simpa only [fastPrice,Bool.false_eq_true,if_false,one_mul] using
      atom_major _ _ _ _ ha hl hd j hs
  obtain ⟨ha,hl,hd⟩ := fast_dual_caps hb ht
  simp only [fastPrice,if_true]
  split
  · exact long_fast hb ht (by assumption) hj
  exact atom_major _ _ _ _ ha hl hd j hs

theorem fast_price (hb : B.correct) (flip : Bool) (hs : 0 ≤ s)
    (hj : j ≤ 2) (i : Mode) :
    ‖wAtom flip B.b 0.54 (gridFreq i) j s‖ ≤ fastPrice flip s j :=
  fast_price_band hb flip hs hj (freq_band i.2)

theorem slow_price (hb : B.correct) (flip : Bool) (hs : 0 ≤ s)
    (j : ℕ) (ht : |t| ≤ 5/6) :
    ‖wAtom flip B.b 0.34 t j s‖ ≤ slowPrice flip s j := by
  cases flip
  · obtain ⟨hl,hd⟩ := (direct_caps B.b ht).1
    have ha : ‖wAmp false B.b 0.34 t‖ ≤ 1 := by simp [wAmp]
    simpa only [slowPrice,Bool.false_eq_true,if_false,one_mul,zero_mul,Real.exp_zero,mul_one]
      using atom_major _ _ _ _ ha hl hd j hs
  obtain ⟨ha,hl,hd⟩ := slow_dual_caps hb ht
  exact atom_major _ _ _ _ ha hl hd j hs

end Interpolation

end PlanarLJ.Spectral
