import SignModel
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- The zeroth jet is tied to the physical kernel on the open half-line.
No derivative at the Fourier origin is imposed. -/
structure SignLaw (B : Bulk ℝ) (K : Kernel) (p : ProfileJet) : Prop where
  bulk : B.correct
  contacts : ContactsAt B K
  value : ∀ b c s, 0 < s → p b c 0 s = gapNorm B K b c s
  step : ∀ b c j s, 0 < s → HasDerivAt (p b c j) (p b c (j+1) s) s

namespace Short

/-- Multiplying the short-range inequality by s turns its constant shift
into a linear term and leaves the following rational square-root factor. -/
def scaled (s : ℝ) := (s+1-2*Real.sqrt s)/s^3
def slope (s : ℝ) := (-2*s-3+5*Real.sqrt s)/s^4
def curve (s : ℝ) := (6*s-35/2*Real.sqrt s+12)/s^5

variable {s : ℝ}

theorem scaled_eq (hs : 0 < s) : scaled s = s * penal Real.sqrt s := by
  rw [scaled,penal,show (Real.sqrt s-1)^2 = s+1-2*Real.sqrt s by
    nlinarith only [Real.sq_sqrt hs.le]]
  field_simp

theorem scaled_diff (hs : 0 < s) : HasDerivAt scaled (slope s) s := by
  have h := hasDerivAt_id' s
  have hr := Real.hasDerivAt_sqrt hs.ne'
  have hx := Real.sqrt_pos.mpr hs
  apply (((h.add_const 1).fun_sub (hr.const_mul 2)).fun_div (h.pow 3)
    (by exact pow_ne_zero _ hs.ne')).congr_deriv
  norm_num only [slope,Nat.cast_ofNat,Pi.pow_apply]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hs.le]
  ring

theorem slope_diff (hs : 0 < s) : HasDerivAt slope (curve s) s := by
  have h := hasDerivAt_id' s
  have hr := Real.hasDerivAt_sqrt hs.ne'
  have hx := Real.sqrt_pos.mpr hs
  apply ((((h.const_mul (-2)).sub_const 3).fun_add (hr.const_mul 5)).fun_div (h.pow 4)
    (by exact pow_ne_zero _ hs.ne')).congr_deriv
  norm_num only [curve,Nat.cast_ofNat,Pi.pow_apply]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hs.le]
  ring

variable {B : Bulk ℝ} {K : Kernel} {p : ProfileJet}

def margin (B : Bulk ℝ) (p : ProfileJet) (s : ℝ) :=
  s*(Dcost + unitCost B * Real.exp (-rate*s) * p false false 0 s) - 36*scaled s

def tangent (B : Bulk ℝ) (p : ProfileJet) (s : ℝ) :=
  Dcost + unitCost B * Real.exp (-rate*s) *
    ((1-rate*s)*p false false 0 s + s*p false false 1 s) - 36*slope s

theorem unweighted (h : SignLaw B K p) (hs : 0 < s) :
    unitCost B * Real.exp (-rate*s) * p false false 0 s = lj (alpha B) s - K.H B s := by
  have hu := unit_pos h.bulk
  have he := Real.exp_pos (rate*s)
  rw [h.value _ _ _ hs]
  simp only [gapNorm,Bool.false_eq_true,if_false,sub_zero,direct,zero_add,neg_mul,Real.exp_neg]
  field_simp

theorem margin_diff (h : SignLaw B K p) (hs : 0 < s) :
    HasDerivAt (margin B p) (tangent B p s) s := by
  have hx := hasDerivAt_id' s
  have he := ((hx.const_mul (-rate)).exp).const_mul (unitCost B)
  have h₀ := h.step false false 0 s hs
  apply ((hx.fun_mul ((he.fun_mul h₀).const_add Dcost)).fun_sub
    ((scaled_diff hs).const_mul 36)).congr_deriv
  unfold tangent
  ring

theorem tangent_diff (h : SignLaw B K p) (hs : 0 < s) :
    HasDerivAt (tangent B p) (shortCurve B p s / s^5) s := by
  have hx := hasDerivAt_id' s
  have he := ((hx.const_mul (-rate)).exp).const_mul (unitCost B)
  have h₀ := h.step false false 0 s hs
  have h₁ := h.step false false 1 s hs
  have hg := (((hx.const_mul rate).const_sub 1).fun_mul h₀).fun_add (hx.fun_mul h₁)
  apply (((he.fun_mul hg).const_add Dcost).fun_sub ((slope_diff hs).const_mul 36)).congr_deriv
  unfold curve shortCurve
  field_simp
  ring

theorem touch (h : SignLaw B K p) :
    margin B p 1 = 0 ∧ tangent B p 1 = 0 := by
  let g := fun s => Dcost + unitCost B * Real.exp (-rate*s) * p false false 0 s
  have he {s : ℝ} (hs : 0 < s) :
      g s = Real.exp (-rate*s) * direct B (K.H B) rate Dcost s := by
    unfold g
    rw [unweighted h hs,direct,← mul_assoc,← Real.exp_add,neg_mul,neg_add_cancel,
        Real.exp_zero,one_mul]
    ring
  obtain ⟨hv,hd⟩ := h.contacts.first
  have hg : g 1 = 0 := by rw [he zero_lt_one,hv,mul_zero]
  have hdg : HasDerivAt g 0 1 := by
    apply (((((hasDerivAt_id' (1:ℝ)).const_mul (-rate)).exp).fun_mul hd).congr_deriv
      (by rw [hv,mul_zero,mul_zero,add_zero])).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with t ht
    exact he ht
  constructor
  · change 1*g 1-36*scaled 1 = 0
    norm_num [hg,scaled]
  · apply (margin_diff h zero_lt_one).unique
    apply (((hasDerivAt_id' (1:ℝ)).fun_mul hdg).fun_sub
      ((scaled_diff zero_lt_one).const_mul 36)).congr_deriv
    norm_num [hg,slope]

/-- Every tangent of the rescaled margin supports it on the entire
short interval. The constant shift contributes no curvature. -/
theorem support (h : SignLaw B K p)
    (hc : ∀ t : ℝ, (855/1000:ℝ)^2 ≤ t → t ≤ (131/100:ℝ)^2 → 0 ≤ shortCurve B p t)
    {a : ℝ} (ha : a ∈ Set.Icc ((855/1000:ℝ)^2) ((131/100:ℝ)^2))
    (hs : s ∈ Set.Icc ((855/1000:ℝ)^2) ((131/100:ℝ)^2)) :
    margin B p a + tangent B p a*(s-a) ≤ margin B p s := by
  have hi := Set.uIcc_subset_Icc ha hs
  have hp (t : ℝ) (hx : t ∈ Set.uIcc a s) : 0 < t := by linarith [(hi hx).1]
  have hm : Bend (fun t => margin B p t - (margin B p a + tangent B p a*(t-a)))
      (fun t => tangent B p t - tangent B p a) a s 0 := by
    refine ⟨by simp,by simp,?_,?_⟩
    · intro t hx
      simpa only [mul_one] using (margin_diff h (hp t hx)).fun_sub
        ((((hasDerivAt_id' t).sub_const a).const_mul (tangent B p a)).const_add (margin B p a))
    intro t hx
    rw [mul_zero]
    exact ⟨_,(tangent_diff h (hp t hx)).sub_const _,div_nonneg (hc t (hi hx).1 (hi hx).2)
      (pow_nonneg (hp t hx).le _)⟩
  simpa only [zero_mul,sub_nonneg] using bend_lower hm

/-- The tangent at the double contact is identically zero. -/
theorem short_sign (h : SignLaw B K p) (ht : SignInputs B p)
    (hs : (855/1000:ℝ)^2 ≤ s) (hs' : s ≤ (131/100:ℝ)^2) :
    36*penal Real.sqrt s ≤ Dcost + lj (alpha B) s - K.H B s := by
  have hpos : 0 < s := by linarith
  have hl := support h ht.short (a := 1) (s := s) (by norm_num [Set.mem_Icc]) ⟨hs,hs'⟩
  rw [(touch h).1,(touch h).2,zero_mul,margin,unweighted h hpos,scaled_eq hpos] at hl
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hl]

end Short

end Interpolation

end PlanarLJ.Spectral
