import SignWaveSeries
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Wave

variable {f : ℝ → ℝ → ℂ} {C : ℝ} {i : ℤ}

def spread (f : ℝ → ℝ → ℂ) (a : ℝ) (e : Bool) (i : ℤ) (u : ℝ) :=
  lineFactor a e i u * f 0.34 (gridFreq i * u)

def column (f : ℝ → ℝ → ℂ) (a : ℝ) (e : Bool) :=
  (∑ i : Mode, ∫ u, spread f a e i u ∂smallMeasure).re

theorem spread_cont (hf : Continuous (f 0.34)) (a : ℝ) (e : Bool) (i : ℤ) :
    Continuous (spread f a e i) := by
  apply Continuous.mul
  · unfold lineFactor
    cases e <;> simp only [Bool.false_eq_true,if_false,if_true,phase,phi] <;> fun_prop
  exact hf.comp (continuous_const.mul continuous_id)

theorem spread_bound (hf : Continuous (f 0.34))
    (h : ∀ t, |t| ≤ 5/6 → ‖f 0.34 t‖ ≤ C)
    (a : ℝ) (e : Bool) (hi : i ∈ modes) :
    ‖∫ u, spread f a e i u ∂smallMeasure‖ ≤
      spectrum i * variation e i.natAbs (fun _ => 1) * C := by
  by_cases hi' : i = 0
  · subst i
    cases e <;> simp [spread,lineFactor,phi,gridFreq,variation]
  apply (norm_integral_le_integral_norm _).trans
  rw [mul_right_comm]
  refine variation_bound (spread_cont hf a e i).norm e (by omega) _ _ ?_
  intro k hk u hu
  have hx := (in_band hk hu).1
  have ht : |gridFreq i*u| ≤ 5/6 := by
    rw [abs_mul,abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans (freq_band hi)
  rw [spread,norm_mul,factor_norm _ _ _ hx.2,mul_one,mul_right_comm (spectrum i) C]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (spectrum_ok hi)
    (shape_nonneg _ _ hx.2)) (h _ ht) (norm_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans (spectrum_ok hi)) (shape_nonneg _ _ hx.2))

theorem column_bound (hf : Continuous (f 0.34)) (hc : 0 ≤ C)
    (h : ∀ t, |t| ≤ 5/6 → ‖f 0.34 t‖ ≤ C) (a : ℝ) (e : Bool) :
    |column f a e| ≤ 123*C := by
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum fun i _ => spread_bound hf h a e i.2).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (variation_le e) hc

theorem piece_line (hf : Continuous (f 0.34)) (a : ℝ) (l c : ℂ) (i : Mode) :
    piece f (Segment.line 0.34 (gridFreq i) a (l * shifted a i) (c * shifted a i)
      (by norm_num) (freq_band i.2)) =
    l * (∫ u, spread f a true i u ∂smallMeasure) +
    c * (∫ u, spread f a false i u ∂smallMeasure) := by
  have hi (e : Bool) : Integrable (spread f a e i) smallMeasure :=
    (spread_cont hf a e i).integrableOn_Ioc
  rw [piece,← integral_const_mul,← integral_const_mul c,
    ← integral_add ((hi true).const_mul _) ((hi false).const_mul _)]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  simp only [Segment.line,Segment.amp,Segment.y,zero_add,spread,lineFactor,
    Bool.false_eq_true,if_false,if_true]
  ring

theorem row_line (hf : Continuous (f 0.34)) (W : Basis) (n : ℕ) :
    row f W (n+2) = W.l n * column f (W.n n) true + W.c n * column f (W.n n) false := by
  rw [row,tsum_fintype]
  simp only [Coefficients.pieces,Basis.data,piece_line hf,Finset.sum_add_distrib,
    ← Finset.mul_sum,Complex.add_re,Complex.re_ofReal_mul,column]

end Wave

end Interpolation

end PlanarLJ.Spectral
