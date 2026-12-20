import InterpLine
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {n : ℤ} (v : ℝ) (d : Bool) {β : ℝ} (u : ℝ) (b : Bool)
  (x : Seq₁ Slot) (w : Seq₁ Tail)

theorem pieces_split (W : Basis) (hb : 0 < β) (hn : 0 < (n:ℝ)) :
    sample n v (W.band.V β) d =
      pointAct n v d β 0.54 W.data.fast + W.p * slowCol n v d β +
        ∑' i, piecesRow n v d W β (i+2) := by
  obtain ⟨hs,he⟩ := pieces_sample v d W.data hb hn
  have hr : Summable (piecesRow n v d W β) := Complex.reCLM.summable hs.prod
  rw [Basis.band,he,hs.tsum_prod,Complex.re_tsum hs.prod,← pieces_points]
  change (∑' i, piecesRow n v d W β i) = _
  rw [← hr.sum_add_tsum_nat_add 2,Finset.sum_range_succ,Finset.sum_range_one]

theorem fast_point (n : ℤ) (β : ℝ) :
    pointAct n v d β 0.54 (family u b x w).data.fast =
      u * finiteAct x (fastCol n v d β) := by
  rw [← fast_mix]
  have he (j : Mode) := family_modes u b x w j.2
  simp only [pointAct,he,mul_assoc,← Finset.mul_sum,Complex.re_ofReal_mul]

def tailAct (w : Seq₁ Tail) (f : Tail → ℝ) := ∑' i, w i * f i

theorem line_sum_eq (n : ℤ) (hb : 0 < β)
    (ht : Summable (fun i : Tail => w i * rationalCol n v d β i)) :
    (∑' i, piecesRow n v d (family u b x w) β (i+2)) =
      u * tailAct w (rationalCol n v d β) := by
  rw [tailAct,ht.tsum_prod,← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [pieces_line n v d hb,tsum_fintype,Fintype.sum_bool]
  by_cases hi : Active i <;> simp [family,masked,rationalCol,hi,mul_add,mul_assoc]

/-- The exact action of the other family's transform on a row,
in the same units as the direct action. -/
theorem read_dual (hb : 0 < β) (hn : 0 < (n:ℝ))
    (ht : Summable (fun i : Tail => w i * rationalCol n v d β i)) :
    sample n v ((family u b x w).band.V β) d =
      u * (finiteAct x (fastCol n v d β) + slow b * slowCol n v d β +
        tailAct w (rationalCol n v d β)) := by
  rw [pieces_split _ _ _ hb hn,fast_point,line_sum_eq _ _ _ _ _ _ _ hb ht]
  simp only [family]
  ring

theorem dual_diff (W : Basis) (hb : 0 < β) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (W.band.V β) s :=
  (values_diff (W.band.admissible.dual W.band.sector hb)
    (W.band.sector.dual hb W.band.admissible.pos) hs).differentiableAt

end Interpolation

end PlanarLJ.Spectral
