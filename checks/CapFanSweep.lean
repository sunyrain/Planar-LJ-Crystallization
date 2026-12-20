import CapFanAngle
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push
open Real Classical

namespace Fan

variable {a b c r : Pt} {X : Config ℝ} {E : Pt → Pt → Prop} {α : ℝ}

private theorem angle_unique {x : ℝ} (hx : (x : Real.Angle) = 0)
    (hl : -(2*π) < x) (hr : x < 2*π) : x = 0 := by
  obtain ⟨n,he⟩ := Real.Angle.coe_eq_zero_iff.mp hx
  rw [zsmul_eq_mul] at he
  rcases lt_trichotomy n 0 with hn|hn|hn
  · have h : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith only [he,hl,mul_le_mul_of_nonneg_right h pi_pos.le]
  · rw [← he,hn,Int.cast_zero,zero_mul]
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  linarith only [he,hr,mul_le_mul_of_nonneg_right h pi_pos.le]

private theorem left_step (hb : a ≠ b) (hc : a ≠ c) (ht : leftOf a b c) :
    ratio a b c * π = reading a b c ∧ 0 < reading a b c ∧ reading a b c < π := by
  have hi : 0 < (quotient a b c).im := by
    rw [quotient_im]
    exact div_pos ht (Complex.normSq_pos.mpr (ray_ne hb))
  have ha := Complex.arg_nonneg_iff.mpr hi.le
  have h₁ : (quotient a b c).arg ≠ 0 := fun h => hi.ne' (Complex.arg_eq_zero_iff.mp h).2
  have h₂ := Complex.arg_lt_pi_iff.mpr (Or.inr hi.ne')
  simp only [ratio_eq hb hc,reading,if_pos ha,abs_of_nonneg ha]
  exact ⟨trivial,lt_of_le_of_ne ha (Ne.symm h₁),h₂⟩

private theorem right_step (hb : a ≠ b) (hc : a ≠ c) (ht : ¬leftOf a b c)
    (hr : turn a b c = 0 → 0 < dot (csub b a) (csub c a) → False) :
    (2-ratio a b c) * π = reading a b c ∧ 0 < reading a b c := by
  have hl := reading_large hb hc ht hr
  refine ⟨?_,pi_pos.trans_le hl⟩
  rw [sub_mul,ratio_eq hb hc]
  simp only [reading] at hl ⊢
  split
  · rename_i h
    rw [abs_of_nonneg h]
    rw [if_pos h] at hl
    linarith only [hl,Complex.arg_le_pi (quotient a b c)]
  rename_i h
  rw [abs_of_neg (lt_of_not_ge h)]
  ring

private theorem unwrap (hb : a ≠ b) (hc : a ≠ c) (hr : a ≠ r)
    (hα : 0 < α*π) (hπ : α*π ≤ 2*π)
    (he : ((α*π : ℝ) : Real.Angle) = (reading a b c : Real.Angle))
    (hcut : c ≠ r → reading a r b + α*π < reading a r c + 2*π) :
    α = reading a r c / π - reading a r b / π + if c = r then 2 else 0 := by
  have hv : ((reading a r b + α*π - reading a r c : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub,Real.Angle.coe_add,he,reading_angle hr hb,reading_angle hb hc,
      reading_angle hr hc]
    abel
  have h₁ := reading_bound a r b
  have h₂ := reading_bound a r c
  by_cases h : c = r
  · rw [if_pos h]
    rw [h,reading_self] at hv ⊢
    have hz := angle_unique (x := reading a r b + α*π - 0 - 2*π)
      (by rw [Real.Angle.coe_sub,hv,Real.Angle.coe_two_pi,sub_self])
      (by linarith only [h₁.1,hα]) (by linarith only [h₁.2,hπ])
    field_simp
    linarith only [hz]
  rw [if_neg h]
  have hz := angle_unique hv (by linarith only [h₁.1,h₂.2,hα]) (by linarith only [hcut h])
  field_simp
  linarith only [hz]

/-- Measured from a fixed neighbouring ray, the sector contributes a
difference of readings. A full period is added precisely when the
second ray is the reference ray. -/
theorem clear_sweep (h : Clear X E ⟨a,b,c,α⟩)
    (hb : a ≠ b) (hc : a ≠ c) (hr : a ≠ r)
    (hb' : b ∈ X) (hc' : c ∈ X) (hr' : r ∈ X)
    (eb : E a b) (ec : E a c) (er : E a r)
    (hh : ∀ y ∈ X, ∀ z ∈ X, E a y → E a z → turn a y z = 0 →
      0 < dot (csub y a) (csub z a) → y = z) :
    α = reading a r c / π - reading a r b / π + if c = r then 2 else 0 := by
  have hlarge (hcr : c ≠ r) (ht : ¬leftOf a r c) : π ≤ reading a r c :=
    reading_large hr hc ht fun hz hd => hcr (hh r hr' c hc' er ec hz hd).symm
  simp only [Clear] at h
  rcases h with ⟨ht,rfl,he⟩|⟨rfl,he,hz⟩
  · obtain ⟨ha,hl,hu⟩ := left_step hb hc ht
    apply unwrap hb hc hr (ha.symm ▸ hl) (by linarith only [ha,hu,pi_pos])
      (congrArg _ ha)
    intro hcr
    by_cases hbr : leftOf a b r
    · have hh' : ¬ leftOf a r c := fun hrc => he r hr' er ⟨hbr,hrc⟩
      linarith only [ha,hu,(reading_bound a r b).2,hlarge hcr hh']
    linarith only [ha,hu,reading_small hr hbr,(reading_bound a r c).1,pi_pos]
  by_cases hbc : b = c
  · obtain rfl := hz hbc r hr' er
    subst c
    have ha : ratio a r r = 0 := by
      apply mul_right_cancel₀ pi_pos.ne'
      rw [ratio_eq hb hb,zero_mul,quotient,Complex.arg_div_self,abs_zero]
    simp [ha,reading_self]
  have hr'₀ : ¬leftOf a b c := (he c hc').1
  obtain ⟨ha,hl⟩ := right_step hb hc hr'₀ (fun hz hd => hbc (hh b hb' c hc' eb ec hz hd))
  have hu := (reading_bound a b c).2
  apply unwrap hb hc hr (ha.symm ▸ hl) (by linarith only [ha,hu]) (congrArg _ ha)
  intro hcr
  obtain ⟨h₁,h₂⟩ := he r hr'
  linarith only [ha,hu,reading_small hr h₁,hlarge hcr h₂]

end Fan

end PlanarLJ.Cap.Push
