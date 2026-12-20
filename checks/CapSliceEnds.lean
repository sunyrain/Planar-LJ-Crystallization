import CapSliceHex
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

open Body
variable {K : Set Pt} {x y : ℝ}

def retreat (z : Pt) : Pt :=
  (z.1/2 + Real.sqrt 3 / 2 * z.2,z.2/2 - Real.sqrt 3 / 2 * z.1)

theorem retreat_left (z : Pt) : advance (retreat z) = z := by
  have hh := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  ext <;> simp only [advance,spin,retreat] <;>
    linarith only [congrArg (fun t : ℝ => t*z.1) hh,congrArg (fun t : ℝ => t*z.2) hh]

namespace Hex

theorem retreat_mem (h : Hex K) {z : Pt} (hz : z ∈ K) : retreat z ∈ K :=
  (h.symmetric _).mp ((retreat_left z).symm ▸ hz : advance (retreat z) ∈ K)

private theorem level (h : Hex K) {z : Pt} (hz : z ∈ K ∩ sector) :
    z.2 ∈ Set.Icc (low (K ∩ sector)) (high (K ∩ sector)) :=
  height_range h.sector_compact (x := z.1) (y := z.2) hz

private theorem perturb (h : Hex K) (hx : (x,y) ∈ K) (hy : Real.sqrt 3 * |y| < x)
    {z : Pt} (hz : z ∈ K) :
    ∃ t : ℝ, 0 < t ∧ ((1-t) • (x,y) + t • z) ∈ K ∩ sector := by
  let q := fun t : ℝ => (1-t) • (x,y) + t • z
  have hq : Continuous q := by unfold q; fun_prop
  have ha : ∀ᶠ t in 𝓝 (0:ℝ), Real.sqrt 3 * |(q t).2| < (q t).1 := by
    apply (continuous_const.mul hq.snd.abs).continuousAt.eventually_lt hq.fst.continuousAt
    simpa [q] using hy
  obtain ⟨t,ht,ht'⟩ := ((ha.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioc 0 1 from Ioc_mem_nhdsGT one_pos)).exists
  exact ⟨t,ht'.1,h.convex hx hz (sub_nonneg.mpr ht'.2) ht'.1.le (by ring),ht.le⟩

/-- An interior point of the angular sector cannot be an extreme
height. The two neighbouring rotations provide the perturbations. -/
theorem extreme (h : Hex K) (hx : (x,y) ∈ K ∩ sector)
    (hy : y = low (K ∩ sector) ∨ y = high (K ∩ sector)) :
    x = Real.sqrt 3 * |y| := by
  have h₀ : Real.sqrt 3 * |y| ≤ x := hx.2
  refine le_antisymm (le_of_not_gt ?_) h₀
  intro hs
  have hp := mul_lt_mul_of_pos_left hs (Real.sqrt_pos.mpr (show (0:ℝ) < 3 by norm_num))
  rw [← mul_assoc,Real.mul_self_sqrt (by norm_num)] at hp
  rcases hy with hy|hy
  · obtain ⟨t,ht,hh⟩ := h.perturb hx.1 hs (h.retreat_mem hx.1)
    have hi := (h.level hh).1
    have hu : 0 < y + Real.sqrt 3*x := by linarith only [hp,neg_le_abs y,abs_nonneg y]
    change low (K ∩ sector) ≤ (1-t)*y + t*(y/2-Real.sqrt 3/2*x) at hi
    linarith only [hi,hy,mul_pos ht hu]
  obtain ⟨t,ht,hh⟩ := h.perturb hx.1 hs (h.advance_mem hx.1)
  have hi := (h.level hh).2
  have hu : 0 < Real.sqrt 3*x-y := by linarith only [hp,le_abs_self y,abs_nonneg y]
  change (1-t)*y + t*(Real.sqrt 3/2*x+y/2) ≤ high (K ∩ sector) at hi
  linarith only [hi,hy,mul_pos ht hu]

theorem wall_flip (h : Hex K) (hy : (Real.sqrt 3 * |y|,y) ∈ K) :
    (Real.sqrt 3 * |-y|,-y) ∈ K ∩ sector := by
  refine ⟨?_,le_refl (Real.sqrt 3 * |-y|)⟩
  have hs := congrArg (fun t : ℝ => t*y) (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))
  rw [abs_neg]
  rcases le_total 0 y with h₀|h₀
  · apply (h.symmetric _).mp
    rw [show spin (Real.sqrt 3/2) (Real.sqrt 3 * |y|,-y) =
        (Real.sqrt 3 * |y|,y) by
      ext <;> simp only [spin,abs_of_nonneg h₀] <;> linarith only [hs]]
    exact hy
  convert h.advance_mem hy using 1
  ext <;> simp only [advance,spin,abs_of_nonpos h₀] <;> linarith only [hs]

end Hex
end PlanarLJ.Cap.Slice
