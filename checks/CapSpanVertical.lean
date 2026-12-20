import CapSpanMass
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Span

open Quant
local notation "k" => Real.sqrt 3
variable {M x y u v r s t : ℝ} {f g : ℝ → ℝ} {a b c d : ℝ}

theorem Strip.increment (hf : Strip M f a b) (h : x ≤ y)
    (hx : -shift M ≤ x) (hy : y ≤ shift M) :
    (y-x)*(3/5*M) ≤ cum f y - cum f x ∧ cum f y - cum f x ≤ (y-x)*M := by
  have hl := intervalIntegral.integral_mono_on h
    (intervalIntegrable_const (c := 3/5*M)) hf.integrable.intervalIntegrable
    fun t ht => hf.fmin (abs_le.mpr ⟨hx.trans ht.1,ht.2.trans hy⟩)
  have hu := intervalIntegral.integral_mono_on h hf.integrable.intervalIntegrable
    (intervalIntegrable_const (c := M)) fun t _ => hf.fmax t
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl hu
  rw [cum_sub hf.integrable]
  exact ⟨hl,hu⟩

/-- Quantiles on the same side are at most 0.076 M apart. Across
the axis both are near the centre, where the widths are large. -/
private theorem ordered (hf : Strip M f a b) (hg : Strip M g c d)
    (he : (∫ z, f z) = ∫ z, g z)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d) (hq : cum f x = cum g y) :
    x ≤ y → |x-y| ≤ shift M ∨ (|x| ≤ shift M ∧ |y| ≤ shift M ∧ |x-y| ≤ M/10) := by
  intro ho
  rw [abs_of_nonpos (sub_nonpos.mpr ho)]
  have hp := shift_pos hf.pos
  by_cases hx₀ : 0 ≤ x
  · have hh := hg.above hy (add_nonneg hx₀ hp.le) (hq.ge.trans (hf.right_shift hg he hx₀))
    exact Or.inl (by linarith only [hh])
  by_cases hy₀ : y ≤ 0
  · have hh := hf.below hx (sub_nonpos.mpr (hy₀.trans hp.le)) ((hg.left_shift hf hy₀).trans hq.ge)
    exact Or.inl (by linarith only [hh])
  have hxn := (not_le.mp hx₀).le
  have hyp := (not_le.mp hy₀).le
  have hr := hf.right_shift hg he (le_refl 0)
  have hl := hg.left_shift hf (le_refl 0)
  rw [zero_add] at hr
  rw [zero_sub] at hl
  have h₁ := hf.toDensity.mono
  have h₂ := hg.toDensity.mono
  have hx' := hf.below hx (neg_nonpos.mpr hp.le) ((hl.trans (h₂ hyp)).trans hq.ge)
  have hy' := hg.above hy hp.le (hq.ge.trans ((h₁ hxn).trans hr))
  right
  refine ⟨abs_le.mpr ⟨hx',hxn.trans hp.le⟩,abs_le.mpr ⟨(neg_nonpos.mpr hp.le).trans hyp,hy'⟩,?_⟩
  have hv := (hf.increment hxn hx' hp.le).1
  have hw := (hg.increment hyp (neg_nonpos.mpr hp.le) hy').1
  have hu := (hf.increment hx' le_rfl (hxn.trans hp.le)).2
  have ht := (hg.increment hy' ((neg_nonpos.mpr hp.le).trans hyp) le_rfl).2
  apply le_of_mul_le_mul_right _ hf.pos
  unfold shift at hu ht hl hr
  linarith only [hv,hw,hu,ht,hr,hl,hq,sq_nonneg M]

theorem Strip.vertical (hf : Strip M f a b) (hg : Strip M g c d)
    (he : (∫ z, f z) = ∫ z, g z)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d) (hq : cum f x = cum g y) :
    |x-y| ≤ shift M ∨ (|x| ≤ shift M ∧ |y| ≤ shift M ∧ |x-y| ≤ M/10) := by
  rcases le_total x y with h|h
  · exact ordered hf hg he hx hy hq h
  rw [abs_sub_comm]
  exact (ordered hg hf he.symm hy hx hq.symm h).imp_right fun ⟨hu,hv,hw⟩ => ⟨hv,hu,hw⟩

end Span

end PlanarLJ.Cap
