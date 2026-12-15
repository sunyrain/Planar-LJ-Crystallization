import SlopeMoment
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

/-- Interpolation acts on the directions, before normalisation. -/
theorem chart_interpolate (B : Bulk ℝ) {x y a b t u : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x = a+b) (hy : y = a*t+b*u) :
    chartSum B x y ≤ a*chartSum B 1 t + b*chartSum B 1 u := by
  unfold chartSum boxSum
  rw [← sum_mul,← sum_mul,← sum_add]
  apply sumCompare
  intro p _
  have he : dot p (vec B.b x y) =
      a*dot p (vec B.b 1 t) + b*dot p (vec B.b 1 u) := by
    simp only [vec,dot,hx,hy]
    ring
  simp only [directionalMoment,abs_modR,he]
  have h := abs_add_le (a*dot p (vec B.b 1 t)) (b*dot p (vec B.b 1 u))
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at h
  linarith only [mul_le_mul_of_nonneg_right h (weightNonneg B p)]

private theorem support_line {x z A D : ℝ} (hn : 3*x^2 + z^2 = 3)
    (h : A^2 + 3*D^2 ≤ (49733/10000:ℝ)^2) :
    A*x+D*z ≤ 49733/10000 := by
  have he : 3*(A*x+D*z)^2 + (A*z-3*D*x)^2 =
      (A^2+3*D^2)*(3*x^2+z^2) := by ring
  rw [hn] at he
  by_contra! hlt
  have hs := pow_lt_pow_left₀ hlt (by norm_num : (0:ℝ) ≤ 49733/10000) (by decide : (2:ℕ) ≠ 0)
  linarith only [he,hs,h,sq_nonneg (A*z-3*D*x)]

private theorem chart_values {B : Bulk ℝ} (hb : B.correct)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    chartSum B 1 0 ≤ 4965521/10^6 ∧
    chartSum B 1 (s/5) ≤ 4997572/10^6 ∧
    chartSum B 1 s ≤ 5160791/10^6 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := slope_totals
  have h := slope_cap hb 0
  rw [h₃] at h
  norm_num at h
  refine ⟨by linarith only [h],?_⟩
  rcases hs with rfl|rfl
  · have h1 := slope_cap hb 1
    have h5 := slope_cap hb 5
    rw [h₄] at h1
    rw [h₅] at h5
    norm_num at h1 h5
    constructor <;> linarith only [h1,h5]
  · have h1 := slope_cap hb (-1)
    have h5 := slope_cap hb (-5)
    rw [h₂] at h1
    rw [h₁] at h5
    norm_num at h1 h5
    constructor <;> linarith only [h1,h5]

/-- Two sectors, split at |y| = x/5. Each interpolant is bounded on
the entire ellipse by its dual norm, so the angle need not be rounded. -/
theorem chart_bound {B : Bulk ℝ} (hb : B.correct) {x y : ℝ}
    (hx : |y| ≤ x) (hn : 3*x^2+y^2 = 3) : chartSum B x y ≤ 49733/10000 := by
  let z := |y|
  have hz : 0 ≤ z := abs_nonneg _
  have hn' : 3*x^2+z^2 = 3 := by rwa [show z^2 = y^2 from sq_abs y]
  obtain ⟨s,hs,he⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ y = s*z := by
    rcases le_total 0 y with h|h
    · exact ⟨1,Or.inl rfl,by rw [one_mul]; exact (abs_of_nonneg h).symm⟩
    · exact ⟨-1,Or.inr rfl,by unfold z; rw [abs_of_nonpos h]; ring⟩
  obtain ⟨h0,h1,h5⟩ := chart_values hb s hs
  change z ≤ x at hx
  by_cases h : 5*z ≤ x
  · have ha := sub_nonneg.mpr h
    have hd : 0 ≤ 5*z := by positivity
    have hi := chart_interpolate B (t:=0) (u:=s/5) ha hd
      (show x = _ by ring) (show y = _ by rw [he]; ring)
    have hl := support_line (A:=4965521/10^6) (D:=160255/10^6) hn' (by norm_num)
    linarith only [hi,hl,mul_le_mul_of_nonneg_left h0 ha,mul_le_mul_of_nonneg_left h1 hd]
  · have ha : 0 ≤ 5*(x-z)/4 := by linarith
    have hd : 0 ≤ (5*z-x)/4 := by linarith
    have hi := chart_interpolate B (t:=s/5) (u:=s) ha hd
      (show x = _ by ring) (show y = _ by rw [he]; ring)
    have hl := support_line (A:=495676725/10^8) (D:=20402375/10^8) hn' (by norm_num)
    linarith only [hi,hl,mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left h5 hd]

end PlanarLJ.RealCheck
