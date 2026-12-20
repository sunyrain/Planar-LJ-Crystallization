import LapFraction
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Laplace

def shortPart (m : ℕ) (t : ℝ) :=
  ∫ y, y^m * Real.exp (-t*y) ∂smallMeasure

theorem short_int (m : ℕ) (t : ℝ) :
    Integrable (fun y => y^m * Real.exp (-t*y)) smallMeasure :=
  Continuous.integrableOn_Ioc (by fun_prop)

theorem short_rec (m : ℕ) (t : ℝ) :
    m*shortPart (m-1) t - t*shortPart m t = Real.exp (-t) - (0:ℝ)^m := by
  let f := fun y : ℝ => y^m * Real.exp (-t*y)
  let g := fun y : ℝ => m*(y^(m-1)*Real.exp (-t*y))-t*(y^m*Real.exp (-t*y))
  have he : (∫ y in (0:ℝ)..1, g y) = f 1 - f 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro y _
      have hy := hasDerivAt_id' y
      apply ((hy.pow m).fun_mul (hy.const_mul (-t)).exp).congr_deriv
      simp only [g,Pi.pow_apply]
      ring
    exact Continuous.intervalIntegrable (by unfold g; fun_prop) _ _
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  change (∫ y, g y ∂smallMeasure) = _ at he
  unfold g at he
  rw [integral_sub ((short_int (m-1) t).const_mul _) ((short_int m t).const_mul _),
    integral_const_mul,integral_const_mul] at he
  simpa only [shortPart,f,one_pow,mul_one,one_mul,mul_zero,Real.exp_zero] using he

variable {t : ℝ}

theorem direct_rec (m : ℕ) (ht : 0 < t) :
    t * J (-(m:ℤ)-3) t = Real.exp (-t) + (m+1:ℝ)*J (-(m:ℤ)-2) t := by
  have h := first (-(m:ℤ)-3) ht
  rw [show -(m:ℤ)-3+1 = -(m:ℤ)-2 by ring] at h
  push_cast at h
  linarith only [h]

theorem complete (m : ℕ) (ht : 0 < t) :
    t^(m+1) * (shortPart m t + J (-(m:ℤ)-2) t) = m.factorial := by
  induction m with
  | zero =>
    have h := first (-2) ht
    have g := short_rec 0 t
    norm_num at h g ⊢
    linarith only [h,g]
  | succ m ih =>
    have g := short_rec (m+1) t
    rw [Nat.add_sub_cancel,Nat.cast_succ,zero_pow (by omega : m+1 ≠ 0),sub_zero] at g
    have he : t*(shortPart (m+1) t + J (-(↑(m+1:ℕ):ℤ)-2) t) =
        (↑m+1)*(shortPart m t + J (-(m:ℤ)-2) t) := by
      rw [Nat.cast_succ,show -((m:ℤ)+1)-2 = -(m:ℤ)-3 by ring]
      linarith only [g,direct_rec m ht]
    rw [pow_succ _ (m+1),mul_assoc,he,mul_left_comm,ih,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_succ]

variable {B : Bulk ℝ} {s : ℝ}

theorem H_split (B : Bulk ℝ) (s : ℝ) :
    baseH B s = unitCost B * (a₀ B * shortPart 5 (qScale B*s) -
      c₀ B * shortPart 2 (qScale B*s)) := by
  rw [baseH_eq,shortPart,shortPart,← integral_const_mul,← integral_const_mul (c₀ B),
    ← integral_sub ((short_int 5 _).const_mul _) ((short_int 2 _).const_mul _),
    ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  dsimp only
  rw [show -Real.pi*u*s/B.b = -(qScale B*s)*u by unfold qScale; ring]
  ring

theorem V_split (hb : B.correct) (hs : 0 < s) :
    -baseV B s = unitCost B * (c₀ B * J 1 (qScale B*s) - a₀ B * J 4 (qScale B*s)) := by
  have ht := mul_pos (qScale_pos hb) hs
  rw [baseV_eq hb,J_eq,J_eq,← integral_const_mul,← integral_const_mul (a₀ B),
    ← integral_sub ((dens_int 1 ht).const_mul _) ((dens_int 4 ht).const_mul _),
    ← integral_const_mul,← integral_neg]
  apply integral_congr_ae
  filter_upwards [small_pos] with u hu
  simp only [dens,if_neg hu.1.ne',zpow_ofNat,
    show -Real.pi*s/(B.b*u) = -(qScale B*s)/u by unfold qScale; ring]
  have h := hu.1
  field_simp
  ring

theorem U_split (hb : B.correct) (hs : 0 < s) :
    lj (alpha B) s - baseH B s =
      unitCost B * (a₀ B * J (-7) (qScale B*s) - c₀ B * J (-4) (qScale B*s)) := by
  have ht := mul_pos (qScale_pos hb) hs
  have he : lj (alpha B) s = unitCost B *
      (a₀ B * (shortPart 5 (qScale B*s)+J (-7) (qScale B*s)) -
       c₀ B * (shortPart 2 (qScale B*s)+J (-4) (qScale B*s))) := by
    have h₅ := complete 5 ht
    have h₂ := complete 2 ht
    norm_num [Nat.factorial] at h₅ h₂
    rw [mul_comm] at h₅ h₂
    rw [(eq_div_iff (by positivity : (qScale B*s)^6 ≠ 0)).mpr h₅,
      (eq_div_iff (by positivity : (qScale B*s)^3 ≠ 0)).mpr h₂]
    have hb₁ := hb.1
    have hz := hb.2.2.1
    have hz' := hb.2.2.2.1
    unfold lj alpha unitCost eStar a₀ c₀ qScale
    field_simp
    ring
  rw [he,H_split]
  ring

end Laplace

end Interpolation

end PlanarLJ.Spectral
