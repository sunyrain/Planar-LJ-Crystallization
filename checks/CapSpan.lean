import CapSpanVertical
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Span

open Quant
local notation "k" => Real.sqrt 3
variable {M x y u v r s t : ℝ} {f g : ℝ → ℝ} {a b c d : ℝ}

theorem Strip.xmax (hf : Strip M f a b) (hx : x ∈ Set.Icc a b) : tip f x ≤ M := by
  nlinarith only [hf.outer x hx,hf.pos,sq_nonneg x]

theorem Strip.central (hf : Strip M f a b) (hx : |x| ≤ shift M) :
    17/20*M ≤ tip f x := by
  have hu := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs,shift] at hu
  nlinarith only [hu,hf.inner x,hf.xpos x,hf.pos]

theorem Strip.align (hf : Strip M f a b) (hg : Strip M g c d) (hy : y ∈ Set.Icc c d)
    (hs : |x-y| ≤ shift M) : tip g y - tip f x ≤ 369/2000 * M := by
  by_cases h : |x| ≤ shift M
  · linarith only [hg.xmax hy,hf.central h,hf.pos]
  have hm : |x|-shift M ≤ |y| := by linarith only [abs_sub_abs_le_abs_sub x y,hs]
  have ht := pow_le_pow_left₀ (sub_nonneg.mpr (not_le.mp h).le) hm 2
  rw [sub_sq,sq_abs,sq_abs,shift] at ht
  have hw : |x| ≤ 29/50 * tip f x := by
    linarith only [hf.slice x,mul_le_mul_of_nonneg_right k_gt.le (abs_nonneg x),abs_nonneg x]
  by_contra! hh
  have hp := hf.pos
  have ha : tip f x + 369/2000 * M < tip g y := by linarith only [hh]
  have hs' := pow_lt_pow_left₀ ha (add_nonneg (hf.xpos x) (by positivity)) (by decide : 2 ≠ 0)
  linarith only [ht,hs',hg.outer y hy,hf.inner x,mul_le_mul_of_nonneg_right hw hp.le,
    mul_le_mul_of_nonneg_right (hf.xmin x) hp.le,sq_nonneg M]

theorem Strip.span (hf : Strip M f a b) (hg : Strip M g c d)
    (he : (∫ z, f z) = ∫ z, g z)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d) (hq : cum f x = cum g y) :
    (tip f x - tip g y)^2 + (x-y)^2 ≤ (M/5)^2 ∧ |x-y| ≤ M/10 := by
  rcases hf.vertical hg he hx hy hq with hv|⟨h₁,h₂,hv⟩
  · have hh : |tip f x - tip g y| ≤ 369/2000*M := abs_sub_le_iff.mpr
      ⟨hg.align hf hx (by rw [abs_sub_comm]; exact hv),hf.align hg hy hv⟩
    have ht := pow_le_pow_left₀ (abs_nonneg _) hh 2
    have hu := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at ht hu
    unfold shift at hv hu
    exact ⟨by linarith only [ht,hu,sq_nonneg M],by linarith only [hv,hf.pos]⟩
  · have hh : |tip f x - tip g y| ≤ 3/20*M := abs_sub_le_iff.mpr
      ⟨by linarith only [hg.central h₂,hf.xmax hx],by linarith only [hf.central h₁,hg.xmax hy]⟩
    have ht := pow_le_pow_left₀ (abs_nonneg _) hh 2
    have hu := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at ht hu
    exact ⟨by linarith only [ht,hu,sq_nonneg M],hv⟩

end Span

end PlanarLJ.Cap
