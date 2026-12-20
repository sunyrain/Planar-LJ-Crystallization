import GaussExplicit
import GaussMoment
import GaussDecay
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

theorem base_decay {B : Bulk ℝ} (hb : B.correct) : Cubic (baseH B) := by
  let q := Real.pi/B.b
  have hq : 0 < q := div_pos Real.pi_pos hb.1
  let C := ampBound B/q^3
  have hc : 0 ≤ C := by unfold C ampBound; positivity
  refine ⟨C*2,by positivity,fun s hs => ?_⟩
  let d := q*s
  let g := fun u => C * (d^3 * u^2 * Real.exp (-d*u))
  have hi : Integrable g smallMeasure :=
    Continuous.integrableOn_Ioc (by unfold g; fun_prop)
  apply (scaled_estimate (small_admissible hb) hs g hi ?_).trans
  · unfold g
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (second_moment (mul_pos hq hs).le) hc
  filter_upwards [small_pos] with u hu
  refine (mul_le_mul_of_nonneg_right (small_estimate B hu) (by positivity :
    0 ≤ ‖atom (smallZ B u) s‖ * s^3)).trans_eq ?_
  rw [atom_norm,smallZ,Complex.ofReal_re,
    show -Real.pi*(u/B.b)*s = -d*u by unfold d q; ring]
  unfold g C d
  field_simp

theorem Frequencies.decay (F : Frequencies) : Cubic F.U :=
  F.admissible.decay (by norm_num : (0:ℝ) < 0.34) (F.param_bound.mono fun _ hx => hx.1)

theorem Frequencies.dual_decay (F : Frequencies) {b : ℝ} (hb : 0 < b) :
    Cubic (F.V b) := by
  apply (F.admissible.dual F.sector hb).decay (show 0 < 0.34/(b^2*2^2) by positivity)
  filter_upwards [F.param_bound,F.admissible.pos] with x hx hp
  have hn := norm_pos_iff.mpr (nz hp)
  rw [Function.comp_apply,partner_re]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul hx.1 (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hn.le hx.2 2) (sq_nonneg b)) (by positivity) hp.le

/-- Physical energy scale on both sides. The second band enters in reverse. -/
structure Kernel where
  first : Basis
  second : Basis

theorem TransformPair.scalar_cont {b : ℝ} {H V : ℝ → ℝ} (h : TransformPair b H V) :
    ContinuousOn H (Set.Ici 0) := by
  have hc : Continuous (fun s : ℝ => (radial H ↑(Real.sqrt s)).re) :=
    Complex.continuous_re.comp (h.cont.comp (Complex.continuous_ofReal.comp Real.continuous_sqrt))
  apply hc.continuousOn.congr
  intro s hs
  simp [radial,norm2,dot,Real.mul_self_sqrt (Set.mem_Ici.mp hs)]

namespace Kernel

def H (K : Kernel) (B : Bulk ℝ) := baseH B + K.first.band.U + K.second.band.V B.b
def V (K : Kernel) (B : Bulk ℝ) := baseV B + K.first.band.V B.b + K.second.band.U

theorem pair (K : Kernel) {B : Bulk ℝ} (hb : B.correct) :
    TransformPair B.b (K.H B) (K.V B) :=
  ((small_pair hb).add (K.first.band.pair hb)).add (K.second.band.reverse hb)

theorem reverse (K : Kernel) {B : Bulk ℝ} (hb : B.correct) :
    TransformPair B.b (K.V B) (K.H B) :=
  (((small_admissible hb).reverse (small_sector hb) hb).add
    (K.first.band.reverse hb)).add (K.second.band.pair hb)

theorem decay (K : Kernel) {B : Bulk ℝ} (hb : B.correct) : Cubic (K.H B) :=
  ((base_decay hb).add K.first.band.decay).add (K.second.band.dual_decay hb.1)

theorem poisson (K : Kernel) {B : Bulk ℝ} (hb : B.correct) : Poisson B (K.H B) (K.V B) :=
  (K.pair hb).dilate.boxes hb

end Kernel

end PlanarLJ.Spectral
