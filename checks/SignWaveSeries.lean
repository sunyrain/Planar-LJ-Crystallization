import SignWaveMoment
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Wave

variable {B : Bulk ℝ}

def jet (F : Frequencies) (β : ℝ) (flip : Bool) (j : ℕ) (s : ℝ) :=
  if flip then waveMoment F.μ (dualAmp β F.a F.param) (partner β ∘ F.param) j s
  else waveMoment F.μ F.a F.param j s

theorem jet_zero (F : Frequencies) (β : ℝ) (flip : Bool) (s : ℝ) :
    jet F β flip 0 s = Real.exp (rate*s)*(if flip then F.V β s else F.U s) := by
  cases flip <;> simp only [jet,Bool.false_eq_true,if_false,if_true,waveMoment_zero,
    Frequencies.V,Frequencies.U]

theorem jet_diff (F : Frequencies) (hb : B.correct) (flip : Bool) (j : ℕ) (s : ℝ) :
    HasDerivAt (jet F B.b flip j) (jet F B.b flip (j+1) s) s := by
  cases flip
  · exact waveMoment_diff F.admissible (param_four F) j s
  exact waveMoment_diff (F.admissible.dual F.sector hb.1) (partner_four hb F) j s

def test (flip : Bool) (β : ℝ) (j : ℕ) (s k t : ℝ) := wAtom flip β k t j s

theorem test_cont (flip : Bool) {β : ℝ} (hb : 0 < β) (j : ℕ) (s : ℝ) :
    Continuous (test flip β j s 0.34) := by
  have hp : (β:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hz (t : ℝ) : (↑(0.34:ℝ):ℂ)-Complex.I*t ≠ 0 := nz (by simp; norm_num)
  unfold test wAtom wAmp wRate jetAtom partner
  cases flip <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    fun_prop (disch := intros; first | exact mul_ne_zero hp (hz _) |
      exact mul_ne_zero (pow_ne_zero _ hp) (hz _))

theorem test_direct (β : ℝ) (j : ℕ) (s k t : ℝ) :
    test false β j s k t = wavePower j (k-Complex.I*t) s := by
  have h : wRate false β k t = (rate:ℂ)-Real.pi*(k-Complex.I*t) := by
    simp only [wRate,Bool.false_eq_true,if_false,rate,Complex.ofReal_mul]
    ring
  simp only [test,wAtom,wAmp,h,Bool.false_eq_true,if_false,one_mul,wavePower]

theorem test_dual (β : ℝ) (j : ℕ) (s k t : ℝ) :
    test true β j s k t =
      1/((β:ℂ)*(k-Complex.I*t)) * wavePower j (partner β (k-Complex.I*t)) s := by
  have h : wRate true β k t = (rate:ℂ)-Real.pi*partner β (k-Complex.I*t) := by
    simp only [wRate,if_true,rate,Complex.ofReal_mul]
    ring
  simp only [test,wAtom,wAmp,h,if_true,wavePower]

theorem at_band (hb : B.correct) (F : Frequencies) (flip : Bool) (j : ℕ) (s : ℝ) :
    Integrable (fun x => F.a x * test flip B.b j s (F.k x) (F.y x)) F.μ ∧
    jet F B.b flip j s =
      (∫ x, F.a x * test flip B.b j s (F.k x) (F.y x) ∂F.μ).re := by
  cases flip
  · simp_rw [test_direct]
    exact ⟨wavePower_int F.admissible (param_four F) j s,rfl⟩
  simp_rw [test_dual,← mul_assoc,mul_one_div]
  exact ⟨wavePower_int (F.admissible.dual F.sector hb.1) (partner_four hb F) j s,rfl⟩

def piece (f : ℝ → ℝ → ℂ) (L : Segment) :=
  ∫ u, L.amp u * f L.k (L.y u) ∂smallMeasure

def row (f : ℝ → ℝ → ℂ) (W : Basis) (n : ℕ) :=
  (∑' i : Mode, piece f (W.data.pieces (n,i))).re

theorem series_jet (hb : B.correct) (W : Basis) (flip : Bool) (j : ℕ) (s : ℝ) :
    let f := test flip B.b j s
    jet W.band B.b flip j s = row f W 0 + row f W 1 + ∑' k, row f W (k+2) := by
  let f := test flip B.b j s
  let g := fun x : (ℕ × Mode) × ℝ =>
    (W.data.pieces x.1).amp x.2 * f (W.data.pieces x.1).k ((W.data.pieces x.1).y x.2)
  have hi : Integrable g (Measure.count.prod smallMeasure) ∧
      jet W.band B.b flip j s = (∫ x, g x ∂Measure.count.prod smallMeasure).re :=
    at_band hb W.band flip j s
  have hs : Summable (fun p => piece f (W.data.pieces p)) :=
    (integrable_count_iff.mp hi.1.integral_prod_left).of_norm
  have hr : Summable (row f W) := Complex.reCLM.summable hs.prod
  have he : jet W.band B.b flip j s = (∑' p, piece f (W.data.pieces p)).re := by
    rw [hi.2,integral_prod g hi.1,integral_countable' hi.1.integral_prod_left]
    simp [Measure.real,piece,g]
  rw [he,hs.tsum_prod,Complex.re_tsum hs.prod]
  change (∑' i, row f W i) = _
  rw [← hr.sum_add_tsum_nat_add 2,Finset.sum_range_succ,Finset.sum_range_one]

end Wave

end Interpolation

end PlanarLJ.Spectral
