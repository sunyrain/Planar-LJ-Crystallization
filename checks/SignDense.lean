import SignZeros
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {B : Bulk ℝ} {K : Kernel} {p : ProfileJet}

private theorem radius_nonneg (b : ℝ) (x : Pt) : 0 ≤ b^2 * norm2 x :=
  mul_nonneg (sq_nonneg _) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

/-- No open set of frequencies can have only marked radii. A symmetric
perturbation works even at the origin, where the first derivative vanishes. -/
theorem dense_unmarked {b : ℝ} (hb : 0 < b) :
    Dense {x : Pt | ¬ Node (b^2 * norm2 x)} := by
  rw [dense_iff_inter_open]
  rintro U hu ⟨x,hx⟩
  by_contra hempty
  let r (z : Pt) := b^2 * norm2 z
  have marked (z : Pt) (hz : z ∈ U) : Node (r z) :=
    of_not_not fun hn => hempty ⟨z,hz,hn⟩
  have hc : Continuous r := by unfold r norm2 dot; fun_prop
  have hconst : ∀ᶠ z in 𝓝 x, r z = r x := by
    filter_upwards [hu.eventually_mem hx, (hc.tendsto x).eventually
      (Metric.ball_mem_nhds (r x) (by norm_num : (0:ℝ) < 1))] with z hz hdist
    obtain ⟨m,hm,_⟩ := marked x hx
    obtain ⟨n,hn,_⟩ := marked z hz
    rw [Real.dist_eq,hn,hm] at hdist
    rw [hn,hm,show n = m from Classical.byContradiction fun ne => (node_distance ne).not_gt hdist]
  have hmov (a : ℝ) : Tendsto (fun t : ℝ => (x.1+a*t,x.2)) (𝓝[>] 0) (𝓝 x) := by
    have hh : Continuous (fun t : ℝ => (x.1+a*t,x.2)) := by fun_prop
    simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,h₁,h₂⟩ := (hpos.and (((hmov 1).eventually hconst).and
    ((hmov (-1)).eventually hconst))).exists
  simp only [r,norm2,dot] at h₁ h₂
  linarith only [h₁,h₂,show 0 < b^2*t^2 by positivity]

theorem density_cont (h : SignLaw B K p) (hi : SignInputs B p) :
    Continuous (h.data hi).density := by
  have hc : Continuous (fun x : Pt => B.b^2 * norm2 x) := by unfold norm2 dot; fun_prop
  exact continuous_const.mul ((K.reverse h.bulk).scalar_cont.comp_continuous hc
    (radius_nonneg _))

theorem density_dense (h : SignLaw B K p) (hp : Tracks B p) (hi : SignInputs B p)
    (hs : ∀ (b : Bool) (s : ℝ), (if b then 1/50 else (131/100:ℝ)^2) ≤ s →
      s ≤ 29/2 → ¬ Node s → 0 < p b false 0 s) :
    Dense {x | 0 < (h.data hi).density x} := by
  apply (dense_unmarked h.bulk.1).mono
  intro x hx
  have hh := off_nodes h hp hi hs true _ (radius_nonneg _ _) hx
  simp only [gapNorm,if_true,Bool.false_eq_true,if_false,sub_zero,weightedDual,
    lt_div_iff₀ (unit_pos h.bulk),zero_mul] at hh
  exact mul_pos h.bulk.1 (pos_of_mul_pos_right hh (Real.exp_pos _).le)

end Interpolation

end PlanarLJ.Spectral
