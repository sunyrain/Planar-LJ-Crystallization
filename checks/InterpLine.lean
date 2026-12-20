import InterpLinear
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable (n : ℤ) (v : ℝ) (d : Bool) (β : ℝ)

theorem point_eval (k t : ℝ) (c : ℂ) (hk : 0.34 ≤ k ∧ k ≤ 0.54) (ht : |t| ≤ 5/6) :
    segmentAt n v d β (Segment.point k t c hk ht) = c * dualAt n v d β k t := by
  rw [segmentAt,smallMeasure,← intervalIntegral.integral_of_le zero_le_one]
  simp [Segment.point,Segment.amp,Segment.y,show phase t 0 = 1 by simp [phase]]

theorem dual_cont {β k : ℝ} (hb : 0 < β) (hk : 0 < k) :
    Continuous (dualAt n v d β k) := by
  have hβ : (β:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hq : (Q n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (q_pos n).ne'
  have hz (t : ℝ) : (k:ℂ)-Complex.I*t ≠ 0 := nz (by simpa using hk)
  unfold dualAt evalAt partner
  cases d <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    fun_prop (disch := intros; first | exact hq | exact mul_ne_zero hβ (hz _) |
      exact mul_ne_zero (pow_ne_zero _ hβ) (hz _))

/-- A unit rational column. The slope column has a constant density,
the value column has the triangular density 1-u. -/
def lineDensity (a : ℝ) (e : Bool) (j : ℤ) (u : ℝ) :=
  let t := gridFreq j
  shifted a j * (if e then phi t else (phi t)^2 * (1-(u:ℂ))) *
    phase (t*u) (-a) * dualAt n v d β 0.34 (t*u)

def lineCol (a : ℝ) (e : Bool) :=
  (∑ j : Mode, ∫ u, lineDensity n v d β a e j u ∂smallMeasure).re

def rationalCol (i : Tail) :=
  if Active i.1 then lineCol n v d β (late i.1) i.2 else 0

variable {β}

theorem line_int (hb : 0 < β) (a : ℝ) (e : Bool) (j : ℤ) :
    Integrable (lineDensity n v d β a e j) smallMeasure := by
  have hc := dual_cont n v d hb (by norm_num : (0:ℝ) < 0.34)
  apply Continuous.integrableOn_Ioc
  unfold lineDensity
  cases e <;> simp only [Bool.false_eq_true,if_false,if_true,phase,phi] <;> fun_prop

theorem line_eval (hb : 0 < β) (a : ℝ) (l c : ℂ) (j : Mode) :
    segmentAt n v d β (Segment.line 0.34 (gridFreq j) a (l * shifted a j) (c * shifted a j)
      (by norm_num) (freq_band j.2)) =
    l * (∫ u, lineDensity n v d β a true j u ∂smallMeasure) +
    c * (∫ u, lineDensity n v d β a false j u ∂smallMeasure) := by
  rw [segmentAt,← integral_const_mul,← integral_const_mul c,
    ← integral_add ((line_int n v d hb a true j).const_mul _)
      ((line_int n v d hb a false j).const_mul _)]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  simp only [Segment.line,Segment.amp,Segment.y,zero_add,lineDensity,Bool.false_eq_true,
    if_false,if_true]
  ring

def piecesRow (W : Basis) (β : ℝ) (i : ℕ) :=
  (∑' j : Mode, segmentAt n v d β (W.data.pieces (i,j))).re

theorem pieces_line (hb : 0 < β) (W : Basis) (i : ℕ) :
    piecesRow n v d W β (i+2) =
      W.l i * lineCol n v d β (W.n i) true +
      W.c i * lineCol n v d β (W.n i) false := by
  rw [piecesRow,tsum_fintype]
  simp only [Coefficients.pieces,Basis.data,line_eval n v d hb,Finset.sum_add_distrib,
    ← Finset.mul_sum,Complex.add_re,Complex.re_ofReal_mul,lineCol]

theorem pieces_points (W : Basis) (β : ℝ) :
    piecesRow n v d W β 0 + piecesRow n v d W β 1 =
    pointAct n v d β 0.54 W.data.fast + W.p * slowCol n v d β := by
  simp only [piecesRow,tsum_fintype,Coefficients.pieces,point_eval,slowCol,pointAct]
  congr 1
  simp only [Basis.data,mul_assoc,← Finset.mul_sum,Complex.re_ofReal_mul]

end Interpolation

end PlanarLJ.Spectral
