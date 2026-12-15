import WindowAudit.Sector

/-! Implications for the sector comparison. The geometric inputs are a bound on
    the variation of the normalized radial coordinate on a facet and the angular
    bounds from the inscribed and circumscribed hexagons. No arrival-time or BV
    argument is included here. -/

noncomputable section
open Real
namespace WindowAudit

theorem sector_radial_ratio {u v x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hd : u-v ≤ 2*x) :
    (1-x+x^2)*(3+u^2) ≤ 3+v^2 := by
  have hp : 0 ≤ 1-x+x^2 := by nlinarith
  by_cases ha : 2*x ≤ u
  · have hq := pow_le_pow_left₀ (sub_nonneg.mpr ha)
      (show u-2*x ≤ v by linarith) 2
    have ht : 0 ≤ 3+x-(1-x)*u := by nlinarith
    have hr := mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hu')) ht
    linarith only [hr,hq]
  · have hq := pow_le_pow_left₀ hu (le_of_not_ge ha) 2
    have hr := mul_le_mul_of_nonneg_left hq hp
    have ht := mul_nonneg (mul_nonneg hx (show 0 ≤ 1-2*x by linarith))
      (show 0 ≤ 3-x+2*x^2 by nlinarith)
    linarith only [hr,ht,sq_nonneg v]

theorem sector_radii {u v x m M a b : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hd : u-v ≤ 2*x)
    (ha : 3*a^2 = m^2*(3+u^2)) (hb : 3*b^2 = m^2*(3+v^2))
    (hb0 : 0 ≤ b) (hM : a ≤ M) :
    a-b ≤ M*(1-Real.sqrt (1-x+x^2)) := by
  have hp : 0 ≤ 1-x+x^2 := by nlinarith
  have h := mul_le_mul_of_nonneg_left (sector_radial_ratio hx hx' hu hu' hd) (sq_nonneg m)
  have hh : a*Real.sqrt (1-x+x^2) ≤ b := by
    apply le_of_sq_le_sq _ hb0
    rw [mul_pow, Real.sq_sqrt hp]
    linarith only [congrArg (fun y => (1-x+x^2)*y) ha, hb, h]
  have hpos : 0 ≤ 1-Real.sqrt (1-x+x^2) := by
    rw [sub_nonneg,Real.sqrt_le_iff]
    exact ⟨by norm_num,by nlinarith⟩
  linarith [mul_le_mul_of_nonneg_right hM hpos]

/-- The constant in the angular estimate is the larger of the two errors. -/
theorem sector_angle {x t : ℝ} (hx : 0 ≤ x)
    (hlo : Real.sqrt 3 / 2 * x ≤ t) (hhi : t ≤ 2 * Real.sqrt 3 / 3 * x) :
    |π/3*x-t| ≤ angleError*x := by
  have h3 : Real.sqrt 3 < (1733:ℝ)/1000 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
  have h : 2*Real.sqrt 3/3 ≤ 2*π/3-Real.sqrt 3/2 := by linarith [Real.pi_gt_d4]
  unfold angleError
  rw [abs_le]
  constructor <;> linarith only [hlo,hhi,mul_le_mul_of_nonneg_right h hx]

/-- The polar cosine formula gives the first estimate of (23). -/
theorem sector_chord {a b M x θ : ℝ} (h0 : 0 ≤ b) (hab : b ≤ a) (hm : a ≤ M)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hr : a-b ≤ M*(1-Real.sqrt (1-x+x^2))) (ht : |θ| ≤ angleError*x) :
    Real.sqrt ((a-b)^2 + 2*a*b*(1-Real.cos θ)) ≤ sectorK*M*(2*Real.sin (π*x)) := by
  have ha := h0.trans hab
  have hM := ha.trans hm
  have hk : 0 ≤ sectorK := by linarith [sectorK_bounds.1]
  have hs : 0 ≤ Real.sin (π*x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have he : 2*(1-Real.cos θ) ≤ θ^2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x:=θ)]
  have he' : θ^2 ≤ (angleError*x)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg θ) ht 2
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have hp : a*b ≤ M^2 := by
    rw [sq]
    exact mul_le_mul hm (hab.trans hm) h0 hM
  have htr := mul_le_mul_of_nonneg_left (he.trans he') (mul_nonneg ha h0)
  have htr' := mul_le_mul_of_nonneg_right hp (sq_nonneg (angleError*x))
  have hrr := pow_le_pow_left₀ (sub_nonneg.mpr hab) hr 2
  have hfinal := mul_le_mul_of_nonneg_left (sector_scalar hx hx') (sq_nonneg M)
  linarith only [htr,htr',hrr,hfinal]

theorem sector_same_angle {x M : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hm : 0 ≤ M) :
    M*π/(6*Real.sqrt 3)*x*(1-x) ≤ sectorK*M*(2*Real.sin (π*x)) := by
  have h3 : (1732:ℝ)/1000 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h : π/(6*Real.sqrt 3) ≤ 4*sectorK := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d4,sectorK_bounds.1]
  have hs := Real.le_sin_mul (x:=2*x) (by positivity) (by linarith)
  rw [show π/2*(2*x)=π*x by ring] at hs
  have hk : 0 ≤ sectorK := by linarith [sectorK_bounds.1]
  calc
    _ ≤ M*π/(6*Real.sqrt 3)*x := mul_le_of_le_one_right (by positivity) (by linarith)
    _ = M*x*(π/(6*Real.sqrt 3)) := by ring
    _ ≤ M*x*(4*sectorK) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg hk hm)]

theorem exterior_eighth {M : ℝ} (hm : M ≤ 22/15) : sectorK*M < 1/8 := by
  have hk : 0 ≤ sectorK := by linarith [sectorK_bounds.1]
  linarith [mul_le_mul_of_nonneg_left hm hk,sectorK_bounds.2]

theorem net_cost_24 {P₀ σ T M F : ℝ} (hT : 0 ≤ T) (hm : M ≤ 22 / 15)
    (hi : P₀ + T / 6 ≤ F) (he : σ ≤ P₀ + sectorK*M*T) :
    σ + T / 24 ≤ F := by
  linarith [mul_le_mul_of_nonneg_right (exterior_eighth hm).le hT]

theorem selection_24 {P₀ σ T M F G : ℝ} (hT : 0 ≤ T) (hm : M ≤ 22/15)
    (hi : P₀ + T/6 ≤ F) (he : σ ≤ P₀ + sectorK*M*T)
    (limits : F ≤ G) (recovery : G ≤ σ) :
    T = 0 ∧ F = σ ∧ G = σ ∧ P₀ = σ := by
  have bound := net_cost_24 hT hm hi he
  have h : T = 0 := by linarith
  subst T
  simp only [mul_zero,zero_div,add_zero] at *
  exact ⟨True.intro,by linarith,by linarith,by linarith⟩

end WindowAudit
