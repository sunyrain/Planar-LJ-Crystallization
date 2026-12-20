import CapPushOrder
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push.Chain
open Smooth

namespace Blow

/-- If a fixed fraction of the upper square is occupied at arbitrarily
small scales, a smaller square is nearly full. At every subsequent step
the near-full square itself supplies that fraction. Monotonicity of the
missing mass fills in the scales between successive contractions. -/
theorem iterate {F E : ℝ → ℝ}
    (mono : Monotone E) (lower : ∀ r, 0 < r → 2*r^2 ≤ F r + E r)
    (step : ∀ d : ℝ, 0 < d → ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0:ℝ), d*r^2 ≤ F r → E (t*r) ≤ η*(t*r)^2)
    (impure : ¬∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0:ℝ), E r ≤ η*r^2) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0:ℝ), F r ≤ δ*r^2 := by
  intro δ hδ
  by_contra h
  let d := min δ 1
  obtain ⟨t,ht,ht',hs⟩ := step d (lt_min hδ one_pos)
  apply impure
  intro η hη
  let ε := min 1 (η*t^2)
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hs ε (lt_min one_pos (by positivity)))
  change 0 < b at hb
  obtain ⟨r,hr,hr',hrb⟩ := ((not_eventually.mp h).and_eventually
    (show ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Set.Ioc 0 b from Ioc_mem_nhdsGT hb)).exists
  let s := t*r
  have hsp : 0 < s := mul_pos ht hr'
  have hsb : s ≤ b := (mul_le_of_le_one_left hr'.le ht'.le).trans hrb
  have h₀ : E s ≤ ε*s^2 :=
    hb' ⟨hr',hrb⟩ ((mul_le_mul_of_nonneg_right (min_le_left δ 1)
      (sq_nonneg r)).trans (not_le.mp hr).le)
  have hpow (k : ℕ) : E (t^k*s) ≤ ε*(t^k*s)^2 := by
    induction k with
    | zero => simpa only [pow_zero,one_mul] using h₀
    | succ k ih =>
      have hp : 0 < t^k*s := by positivity
      have hq : t^k*s ≤ b := (mul_le_of_le_one_left hsp.le
        (pow_le_one₀ ht.le ht'.le)).trans hsb
      rw [pow_succ',mul_assoc]
      apply hb' ⟨hp,hq⟩
      have h₁ := mul_le_mul_of_nonneg_right (show d ≤ 1 from min_le_right _ _)
        (sq_nonneg (t^k*s))
      have h₂ := mul_le_mul_of_nonneg_right (show ε ≤ 1 from min_le_left _ _)
        (sq_nonneg (t^k*s))
      linarith only [h₁,h₂,ih,lower _ hp]
  filter_upwards [Ioc_mem_nhdsGT hsp] with u hu
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hu.1 hsp) ((div_le_one hsp).mpr hu.2) ht ht'
  have hku := (lt_div_iff₀ hsp).mp hk
  rw [pow_succ',mul_assoc] at hku
  calc
    E u ≤ E (t^k*s) := mono ((div_le_iff₀ hsp).mp hk')
    _ ≤ ε*(t^k*s)^2 := hpow k
    _ ≤ (η*t^2)*(t^k*s)^2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    _ = η*(t*(t^k*s))^2 := by ring
    _ ≤ η*u^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hku.le _) hη.le

end Blow
end PlanarLJ.Cap.Push.Chain
