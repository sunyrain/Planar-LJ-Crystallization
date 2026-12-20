import GaussTheta
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

def heat (c : ℝ) := ∑' p, Real.exp (-Real.pi*c*form p)

theorem heat_sum {c : ℝ} (hc : 0 < c) :
    Summable (fun p => Real.exp (-Real.pi*c*form p)) := by
  simpa only [atom_norm,Complex.ofReal_re] using (plane_sum (z:=↑c) hc).norm

theorem heat_nonneg (c : ℝ) : 0 ≤ heat c :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

theorem heat_cast (c : ℝ) : (heat c : ℂ) = theta c := by
  rw [heat,Complex.ofReal_tsum,theta]
  apply tsum_congr
  intro p
  simp [atom]

theorem heat_decreases {c : ℝ} (hc : 1 ≤ c) : heat c ≤ heat 1 := by
  apply (heat_sum (by linarith : 0 < c)).tsum_le_tsum _ (heat_sum zero_lt_one)
  intro p
  apply Real.exp_monotone
  have := form_nonneg p
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc Real.pi_pos.le) this]

theorem heat_bound {B : Bulk ℝ} (hb : B.correct) {c : ℝ} (hc : 0 < c) :
    heat c ≤ heat 1 + heat 1 / B.b * (1/c) := by
  have hb' := hb.1
  have ht := heat_nonneg 1
  rcases le_total 1 c with h|h
  · exact le_add_of_le_of_nonneg (heat_decreases h) (by positivity)
  have hh : heat c = 1/(B.b*c)*heat (1/(B.b^2*c)) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,heat_cast,heat_cast,theta_dual hb (z:=↑c) hc]
    unfold partner
    push_cast
    rfl
  have hi : 1 ≤ 1/(B.b^2*c) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show B.b^2 = 3/4 by nlinarith [hb.2.1]]
  rw [hh]
  apply le_add_of_nonneg_of_le ht
  exact (mul_le_mul_of_nonneg_left (heat_decreases hi)
    (show 0 ≤ 1/(B.b*c) by positivity)).trans_eq (by ring)

end PlanarLJ.Spectral
