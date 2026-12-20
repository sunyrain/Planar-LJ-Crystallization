import CapSpanBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Span

open Quant
local notation "k" => Real.sqrt 3
variable {M x y u v r s t : ℝ} {f g : ℝ → ℝ} {a b c d : ℝ}

theorem Strip.right_shift (hf : Strip M f a b) (hg : Strip M g c d)
    (he : (∫ z, f z) = ∫ z, g z) (hy : 0 ≤ y) :
    cum f y ≤ cum g (y+shift M) := by
  by_cases hx : d ≤ y+shift M
  · exact (hf.toDensity.bounds y).2.trans (he.le.trans
      (hg.toTarget.right.ge.trans (hg.toDensity.mono hx)))
  have ht : y ≤ d-shift M := by linarith only [hx]
  have hh := intervalIntegral.integral_mono_on ht
    (hg.integrable.comp_add_right (shift M)).intervalIntegrable
    hf.integrable.intervalIntegrable fun u hu =>
      hf.compare hg (y := u) (x := u+shift M) (by
        rw [abs_of_nonneg (hy.trans hu.1),abs_of_nonneg (add_nonneg (hy.trans hu.1)
          (shift_pos hf.pos).le)])
  rw [intervalIntegral.integral_comp_add_right,sub_add_cancel,← cum_sub hg.integrable,
    ← cum_sub hf.integrable,hg.toTarget.right] at hh
  linarith only [he,hh,(hf.toDensity.bounds (d-shift M)).2]

theorem Strip.left_shift (hf : Strip M f a b) (hg : Strip M g c d)
    (hy : y ≤ 0) : cum g (y-shift M) ≤ cum f y := by
  by_cases hx : y-shift M ≤ c
  · exact (hg.toDensity.mono hx).trans (hg.toTarget.left.le.trans (hf.toDensity.bounds y).1)
  have ht : c+shift M ≤ y := by linarith only [hx]
  have hh := intervalIntegral.integral_mono_on ht
    (hg.integrable.comp_add_right (-shift M)).intervalIntegrable
    hf.integrable.intervalIntegrable fun u hu =>
      hf.compare hg (y := u) (x := u+-shift M) (by
        have hz := hu.2.trans hy
        rw [abs_of_nonpos hz,abs_of_nonpos (by linarith only [hz,shift_pos hf.pos] :
            u+-shift M ≤ 0)]
        linarith only)
  rw [intervalIntegral.integral_comp_add_right,add_neg_cancel_right,
    ← cum_sub hg.integrable,← cum_sub hf.integrable,hg.toTarget.left] at hh
  rw [sub_eq_add_neg]
  linarith only [hh,(hf.toDensity.bounds (c+shift M)).1]

theorem Strip.above (hf : Strip M f a b) (hx : x ∈ Set.Icc a b)
    (hy : 0 ≤ y) (he : cum f x ≤ cum f y) : x ≤ y := by
  by_contra! h
  exact (hf.toTarget.strict (show y ∈ Set.Icc a b from
    ⟨hf.start.trans hy,h.le.trans hx.2⟩) hx h).not_ge he

theorem Strip.below (hf : Strip M f a b) (hx : x ∈ Set.Icc a b)
    (hy : y ≤ 0) (he : cum f y ≤ cum f x) : y ≤ x := by
  by_contra! h
  exact (hf.toTarget.strict hx (show y ∈ Set.Icc a b from
    ⟨hx.1.trans h.le,hy.trans hf.stop⟩) h).not_ge he

end Span

end PlanarLJ.Cap
