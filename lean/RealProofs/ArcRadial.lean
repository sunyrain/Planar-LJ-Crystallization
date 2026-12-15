import ArcWidth
import LJ.Compression
open Real
noncomputable section
namespace PlanarLJ.RealCheck


theorem power_line {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℕ) :
    s^(n+1) + ((n:ℝ)+1)*s^n*(t-s) ≤ t^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have h := mul_le_mul_of_nonneg_left ih ht
    have h' : 0 ≤ ((n:ℝ)+1)*s^n*(t-s)^2 := by positivity
    rw [pow_succ s (n+1),pow_succ s n,pow_succ t (n+1)]
    rw [pow_succ s n] at h
    linarith only [h,h']

def forceScore (r x : ℝ) := (r^6*(2*r+18/25*x) - 107/40*(r+18/25*x))/r^13
def linearGap (l r x P : ℝ) :=
  P*l^12*(13*r-12*l) + (ampUnit:ℝ)*(107/40*(r+18/25*x)-r^6*(2*r+18/25*x))

private theorem edge_tangent {t r x : ℝ} (ht : 1 ≤ t) (hr : 1 ≤ r) (hx : -1 ≤ x) :
    r^6*(2*r+18/25*x) + (2*r^6 + 6*r^5*(2*r+18/25*x))*(t-r) ≤
       t^6*(2*t+18/25*x) := by
  have hr' : 0 ≤ r := by linarith
  have h := power_line hr' (by linarith : 0 ≤ t) 5
  norm_num at h
  have h' : 0 ≤ 12*r^5*(t-r)^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 2*t+18/25*x),h']

private theorem gap_between {l h r x P : ℝ} (hl : 1 ≤ l) (ha : l ≤ r) (hb : r ≤ h)
    (hx : -1 ≤ x) (h₀ : 0 ≤ linearGap l l x P) (h₁ : 0 ≤ linearGap l h x P) :
    0 ≤ linearGap l r x P := by
  rcases (ha.trans hb).eq_or_lt with he|he
  · rw [le_antisymm (hb.trans he.ge) ha]
    exact h₀
  have hS : (0:ℝ) ≤ ampUnit := by norm_num [ampUnit]
  have a := mul_le_mul_of_nonneg_left (edge_tangent hl (hl.trans ha) hx) hS
  have b := mul_le_mul_of_nonneg_left (edge_tangent (hl.trans (ha.trans hb)) (hl.trans ha) hx) hS
  have h₂ := mul_nonneg (sub_nonneg.mpr hb) h₀
  have h₃ := mul_nonneg (sub_nonneg.mpr ha) h₁
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr he)
  unfold linearGap at h₂ h₃ ⊢
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr ha)]

/-- Endpoint checks and one nonnegative mass dominating the polynomial
give a majorant between radial endpoints, without rounding the radius. -/
theorem radial_majorant {l h r x P M : ℝ} (hl : 1 ≤ l) (ha : l ≤ r) (hb : r ≤ h)
    (hx : -1 ≤ x) (h₀ : 0 ≤ linearGap l l x P) (h₁ : 0 ≤ linearGap l h x P)
    (hP : P ≤ M) (hM : 0 ≤ M) :
    (ampUnit:ℝ)*forceScore r x ≤ M := by
  have hr : 0 < r := by linarith
  have hgap := gap_between hl ha hb hx h₀ h₁
  have ht := power_line (by linarith : 0 ≤ l) hr.le 12
  norm_num at ht
  have hl' : 0 < l := by linarith
  have hp := mul_le_mul_of_nonneg_right hP
    (by exact mul_nonneg (by positivity) (by linarith) :
      0 ≤ l^12*(13*r-12*l))
  rw [forceScore,← mul_div_assoc,div_le_iff₀ (by positivity)]
  unfold linearGap at hgap
  linarith only [hgap,hp,mul_le_mul_of_nonneg_left ht hM]

theorem residual_eval (p : Cubic) (l r : ℤ) (x : ℝ) :
    (residual p l r).val x =
      25*40*(radialUnit:ℝ)^13 * linearGap (realRad l) (realRad r) x (p.val x) := by
  unfold Cubic.val residual linearGap realRad
  dsimp only
  push_cast
  have hp : (0:ℝ) < radialUnit := by norm_num [radialUnit]
  field_simp
  ring

private theorem certify_endpoint {p : Cubic} {l h r : ℤ} {x : ℝ}
    (hc : cubOK (residual p l r) (2*radialUnit) (-(2*radialUnit)) (min h (2*radialUnit)) 2 = true)
    (hx : -1 ≤ x) (hx' : x ≤ 1) (hxh : x ≤ realRad h/2) :
    0 ≤ linearGap (realRad l) (realRad r) x (p.val x) := by
  have hq : (0:ℝ) < radialUnit := by norm_num [radialUnit]
  have hd : (0:ℤ) < 2*radialUnit := by decide
  have hD : (0:ℝ) < ↑(2*radialUnit:ℤ) := by exact_mod_cast hd
  have hlo : (↑(-(2*radialUnit):ℤ):ℝ)/↑(2*radialUnit:ℤ) ≤ x := by
    rw [Int.cast_neg,neg_div,div_self hD.ne']
    exact hx
  have hhi : (x:ℝ) ≤ ↑(min h (2*radialUnit):ℤ)/↑(2*radialUnit:ℤ) := by
    rw [le_div_iff₀ hD,Int.cast_min]
    refine le_min ?_ ?_
    · unfold realRad at hxh
      push_cast
      field_simp at hxh
      linarith
    · exact mul_le_of_le_one_left hD.le hx'
  have he := cub_sound hd hc hlo hhi
  rw [residual_eval] at he
  exact nonneg_of_mul_nonneg_right he (by positivity)

theorem band_sound {cs : List RingData} (hc : cs.all circleOK = true)
    {l h : ℤ} {qs : List ℕ} (hv : bandOK cs l h qs = true) {r θ : ℝ}
    (hl : 1 ≤ realRad l) (ha : realRad l ≤ r) (hb : r ≤ realRad h) (hx : cos θ ≤ r/2) :
    (ampUnit:ℝ)*forceScore r (cos θ) ≤ allMass cs r θ := by
  simp only [bandOK,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hh : cos θ ≤ realRad h/2 := by linarith
  have h₁ := certify_endpoint hv.1.2 (neg_one_le_cos θ) (cos_le_one θ) hh
  have h₂ := certify_endpoint hv.2 (neg_one_le_cos θ) (cos_le_one θ) hh
  apply radial_majorant hl ha hb (neg_one_le_cos θ) h₁ h₂
    (credits_sound hc (hl.trans ha) ha hb qs θ)
  rw [← PlanarLJ.Localization.sum_zero cs]
  apply PlanarLJ.Box.sumCompare
  exact fun C hC => massAt_pos (List.all_eq_true.mp hc C hC) r θ

theorem bands_sound {cs : List RingData} (hc : cs.all circleOK = true)
    {l u : ℤ} {B : List (ℤ × List ℕ)} (hv : bandsOK cs l u B = true) {r θ : ℝ}
    (hl : 1 ≤ realRad l) (ha : realRad l ≤ r) (hb : r ≤ realRad u) (hx : cos θ ≤ r/2)
    (htu : l < u) :
    (ampUnit:ℝ)*forceScore r (cos θ) ≤ allMass cs r θ := by
  have helper {v : ℤ} {L : List (ℤ × List ℕ)} (hh : bandsOK cs v u L = true) : v ≤ u := by
    induction L generalizing v with
    | nil => simp only [bandsOK,decide_eq_true_eq] at hh; exact hh.ge
    | cons a L ih =>
      obtain ⟨h,qs⟩ := a
      rw [bandsOK,Bool.and_eq_true] at hh
      have h₀ := hh.1
      simp only [bandOK,Bool.and_eq_true,decide_eq_true_eq] at h₀
      exact h₀.1.1.trans (ih hh.2)
  induction B generalizing l with
  | nil =>
    rw [bandsOK,decide_eq_true_eq] at hv
    exact False.elim (htu.ne hv.symm)
  | cons a B ih =>
    obtain ⟨h,qs⟩ := a
    rw [bandsOK,Bool.and_eq_true] at hv
    rcases le_or_gt r (realRad h) with hr|hr
    · exact band_sound hc hv.1 hl ha hr hx
    have hne : h ≠ u := by intro e; subst h; linarith
    have h₀ := hv.1
    simp only [bandOK,Bool.and_eq_true,decide_eq_true_eq] at h₀
    exact ih hv.2 (hl.trans (rad_mono h₀.1.1)) hr.le ((helper hv.2).lt_of_ne hne)

end PlanarLJ.RealCheck
