import GaussMass
import GaussBound
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {a z : α → ℂ}

theorem scaled_atom (r : ℝ) (z : ℂ) (s : ℝ) :
    atom z (r*s) = atom (↑r*z) s := by
  simp only [atom,Complex.ofReal_mul]
  congr 1
  ring

/-- Dominated summation on the coefficient pairs, including the origin.
The dominating integral only uses the two moments in Admissible. -/
theorem Admissible.lattice_sum (h : Admissible μ a z)
    {B : Bulk ℝ} (hb : B.correct) {r : ℝ} (hr : 0 < r) :
    HasSum (fun p => mix μ a z (r*form p)) (∫ x, a x * theta (r*z x) ∂μ) := by
  classical
  let f := fun p : Index => fun x => a x * atom (z x) (r*form p)
  let g := fun p : Index => fun x => ‖f p x‖
  have hm (p : Index) : AEStronglyMeasurable (f p) μ :=
    (h.at_s (mul_nonneg hr.le (form_nonneg p))).1
  have hp (x : α) (hx : 0 < (z x).re) : 0 < ((r:ℂ)*z x).re := by
    rw [Complex.re_ofReal_mul]; exact mul_pos hr hx
  have hs (x : α) (hx : 0 < (z x).re) : Summable (fun p => f p x) := by
    simp only [f,scaled_atom]
    exact (plane_sum (hp x hx)).mul_left _
  have hi : Integrable (fun x => ∑' p, g p x) μ := by
    have hmeas : AEStronglyMeasurable (fun x => ∑' p, g p x) μ := by
      apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset Index))
        (f := fun S x => ∑ p ∈ S, g p x)
      · intro S
        exact Finset.aestronglyMeasurable_fun_sum S (fun i _ => (hm i).norm)
      filter_upwards [h.pos] with x hx
      exact (hs x hx).norm.hasSum
    apply ((h.mass.norm.mul_const (heat 1)).add
      (h.moment.mul_const (heat 1 / B.b / r))).mono' hmeas
    filter_upwards [h.pos] with x hx
    have he : (∑' p, g p x) = ‖a x‖ * heat (r*(z x).re) := by
      simp only [g,f,scaled_atom,norm_mul,atom_norm,Complex.re_ofReal_mul,tsum_mul_left,heat]
    rw [he,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (norm_nonneg _) (heat_nonneg _))]
    refine (mul_le_mul_of_nonneg_left (heat_bound hb (mul_pos hr hx)) (norm_nonneg _)).trans_eq ?_
    rw [Pi.add_apply]
    ring
  refine hasSum_integral_of_dominated_convergence (F:=f) g hm
    (fun _ => Eventually.of_forall fun _ => le_rfl)
    (h.pos.mono (fun x hx => (hs x hx).norm)) hi ?_
  filter_upwards [h.pos] with x hx
  simp only [f,scaled_atom]
  exact (plane_sum (hp x hx)).hasSum.mul_left _

end PlanarLJ.Spectral
