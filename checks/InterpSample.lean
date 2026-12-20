import InterpMoment
import InterpJet
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

def evalAt (n : ℤ) (v : ℝ) (d : Bool) (z : ℂ) :=
  Complex.exp (↑Real.pi * (v-z) * n) / ↑(Q n) *
    (if d then ↑Real.pi*(v-z) - ↑(Δ n) else 1)

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {a z : α → ℂ}
variable {n : ℤ} (v : ℝ)

theorem evalAt_expansion (n : ℤ) (d : Bool) (c z : ℂ) :
    c * evalAt n v d z =
      ↑(Real.exp (Real.pi*v*n)/Q n) *
        (if d then c * gaussPower 1 z n + ↑(Real.pi*v-Δ n)*(c * atom z n) else c * atom z n) := by
  rw [evalAt,Complex.ofReal_div,Complex.ofReal_exp]
  have he : (↑Real.pi:ℂ) * (v-z) * n = ↑(Real.pi*v*n) + -↑Real.pi*z*n := by
    push_cast
    ring
  rw [he,Complex.exp_add]
  cases d <;> simp only [Bool.false_eq_true,if_false,if_true,gaussPower,atom,pow_one] <;>
    push_cast <;> ring

theorem measure_sample (d : Bool) (h : Admissible μ a z) (k : Sector μ z) (hn : 0 < (n:ℝ)) :
    Integrable (fun x => a x * evalAt n v d (z x)) μ ∧
    sample n v (values μ a z) d = (∫ x, a x * evalAt n v d (z x) ∂μ).re := by
  have h0 := h.at_s hn.le
  have h1 := gaussPower_int h k 1 hn
  simp_rw [evalAt_expansion]
  cases d
  · simp only [Bool.false_eq_true,if_false]
    refine ⟨h0.const_mul _,?_⟩
    rw [integral_const_mul,Complex.re_ofReal_mul]
    rfl
  · simp only [if_true]
    refine ⟨(h1.add (h0.const_mul _)).const_mul _,?_⟩
    rw [integral_const_mul,integral_add h1 (h0.const_mul _),integral_const_mul,
      Complex.re_ofReal_mul,Complex.add_re,Complex.re_ofReal_mul,sample,if_pos rfl,
      (values_diff h k hn).deriv]
    rfl

def dualAt (n : ℤ) (v : ℝ) (d : Bool) (b k t : ℝ) :=
  (1 / ((b:ℂ) * (k-Complex.I*t))) * evalAt n v d (partner b (k-Complex.I*t))

def segmentAt (n : ℤ) (v : ℝ) (d : Bool) (b : ℝ) (L : Segment) :=
  ∫ u, L.amp u * dualAt n v d b L.k (L.y u) ∂smallMeasure

theorem pieces_sample (d : Bool) (W : Coefficients) {b : ℝ} (hb : 0 < b)
    (hn : 0 < (n:ℝ)) :
    Summable (fun p => segmentAt n v d b (W.pieces p)) ∧
    sample n v (W.frequencies.V b) d = (∑' p, segmentAt n v d b (W.pieces p)).re := by
  have hf := W.frequencies.admissible
  have hg := W.frequencies.sector
  obtain ⟨hi,he⟩ := measure_sample v d (hf.dual hg hb) (hg.dual hb hf.pos) hn
  let f := fun p : (ℕ × Mode) × ℝ =>
    (W.pieces p.1).amp p.2 * dualAt n v d b (W.pieces p.1).k ((W.pieces p.1).y p.2)
  have ha : Integrable f (Measure.count.prod smallMeasure) ∧
      sample n v (W.frequencies.V b) d =
        (∫ p, f p ∂Measure.count.prod smallMeasure).re := by
    simp only [f,dualAt,← mul_assoc,mul_one_div]
    exact ⟨hi,he⟩
  refine ⟨(integrable_count_iff.mp ha.1.integral_prod_left).of_norm,?_⟩
  rw [ha.2,integral_prod f ha.1,integral_countable' ha.1.integral_prod_left]
  simp [Measure.real,segmentAt,f]

end Interpolation

end PlanarLJ.Spectral
