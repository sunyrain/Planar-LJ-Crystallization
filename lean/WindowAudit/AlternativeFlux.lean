import WindowAudit.Basic

/-! Scalar steps for the supplementary qualitative argument.
    The Cartesian reduction, Bernstein coefficients and geometric inputs
    are checked or discussed separately in research/. -/
namespace WindowAudit

theorem flux_budget_short {t : ℝ} (ht : t ≤ 1/5) :
    (77/5)*t^2 ≤ t^2*(34-140*t+235*t^2) := by
  have h : 0 ≤ (1/5-t)*(93-235*t) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg (sq_nonneg t) h]

theorem flux_hull_slack (t : ℝ) : 1-5*t/2-77*t^2/5 < 111/100 := by
  nlinarith [sq_nonneg (308*t+25)]

/-- A Fourier bound for three short edges. -/
theorem flux_short_ratio (p x : ℝ) :
    30*p*x ≤ (10607/1000)*(x^2+2*p^2) := by
  nlinarith [sq_nonneg (10607*x-15000*p), sq_nonneg p]

theorem flux_cubic_gap (u v : ℝ) :
    (u^2+v^2)^3 - (u^3+v^3)^2 = (u*v)^2*(3*(u^2+v^2)-2*u*v) := by ring

/-- Coordinates for a pair of short edges and the negative real long edge. -/
theorem flux_cartesian (x h : ℝ) :
    (x^5-10*x^3*h+5*x*h^2)^2 + h*(5*x^4-10*x^2*h+h^2)^2 = (x^2+h)^5 := by
  ring

theorem flux_two_faces {W h Δ : ℝ} (hh : 0 ≤ h)
    (hd : W + 445/1000*h ≤ Δ) :
    39/5*W + 111/100*h ≤ 39/5*Δ := by linarith

theorem flux_four_shells {M c : ℝ} (hM : M ≤ 1497/1000)
    (hc : 0 ≤ c) (hc' : c < 17/200) :
    7489/7800000 < 5/39 - c*M := by
  linarith [mul_le_mul_of_nonneg_left hM hc]

theorem flux_ten_shells {M c : ℝ} (hM : M ≤ 22/15)
    (hc : 0 ≤ c) (hc' : c < 17/200) :
    23/6500 < 5/39 - c*M := by
  linarith [mul_le_mul_of_nonneg_left hM hc]

theorem flux_qualitative {E P T σ r : ℝ} (ht : 0 ≤ T)
    (hr : 7489/7800000 < 5/39 - r)
    (loss : P + 5/39*T ≤ E) (saving : σ - P ≤ r*T)
    (minimizer : E ≤ σ) : T = 0 := by
  by_contra h
  have hp : 0 < T := lt_of_le_of_ne ht (Ne.symm h)
  have hg : 0 < (5/39-r)*T := mul_pos (by linarith) hp
  linarith

end WindowAudit
