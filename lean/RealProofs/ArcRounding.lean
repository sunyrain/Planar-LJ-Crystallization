import ArcMass
open Real
noncomputable section
namespace PlanarLJ.RealCheck

private theorem floor_scale {n k : ℤ} (hk : 0 < k) {a : ℝ}
    (ha : (n:ℝ)/k = a) :
    (↑(n/k:ℤ):ℝ) ≤ a ∧ a < ↑(n/k:ℤ)+1 := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  rw [← ha]
  exact ⟨(le_div_iff₀ hp).mpr (by exact_mod_cast Int.ediv_mul_le n hk.ne'),
    (div_lt_iff₀ hp).mpr (by exact_mod_cast Int.lt_ediv_add_one_mul_self n hk)⟩

private theorem floor_mode {n k : ℤ} (hk : 0 < k) {a : ℝ}
    (ha : (n:ℝ)/k = a) (θ : ℝ) :
    (↑(n/k:ℤ):ℝ)*cos θ ≤ a*cos θ+1 := by
  obtain ⟨h₀,h₁⟩ := floor_scale hk ha
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₀) (show 0 ≤ 1+cos θ by linarith [neg_one_le_cos θ]),h₁]

def smallAngle (q : ℤ) := 2*arctan ((q:ℝ)/widthUnit)

theorem chart_fractions (q : ℤ) :
    cos (smallAngle q) = ((widthUnit:ℝ)^2-(q:ℝ)^2)/((widthUnit:ℝ)^2+(q:ℝ)^2) ∧
    sin (smallAngle q) = 2*(q:ℝ)*widthUnit/((widthUnit:ℝ)^2+(q:ℝ)^2) := by
  obtain ⟨h₁,h₂⟩ := tan_chart ((q:ℝ)/widthUnit)
  have hp : (0:ℝ) < widthUnit := by norm_num [widthUnit]
  have hd : 0 < (widthUnit:ℝ)^2+(q:ℝ)^2 := by positivity
  unfold smallAngle
  rw [h₁,h₂]
  constructor <;> field_simp

private theorem floor_const (q : ℤ) (p : Cubic) (hq : 0 ≤ q) (hp : 0 ≤ p.a) :
    (↑(p.a*(2*q*(3*widthUnit^2-q^2))/(3*widthUnit^3):ℤ):ℝ) ≤ p.a*smallAngle q := by
  have hQ : (0:ℝ) < widthUnit := by norm_num [widthUnit]
  have h : 0 ≤ (q:ℝ)/widthUnit := div_nonneg (by exact_mod_cast hq) hQ.le
  have ht := mul_le_mul_of_nonneg_left (atan_lower h) (show 0 ≤ 2*(p.a:ℝ) by
    have : 0 ≤ (p.a:ℝ) := by exact_mod_cast hp
    positivity)
  unfold smallAngle
  apply le_trans (floor_scale (n:=p.a*(2*q*(3*widthUnit^2-q^2))) (k:=3*widthUnit^3)
    (by decide) rfl).1
  push_cast
  field_simp at ht ⊢
  linarith only [ht]

/-- Integer weights are lower certificates for the mass of a genuine arc.
The constant debit covers errors of either sign in the three cosine modes. -/
theorem tiny_lower (p : Cubic) (hp : 0 ≤ p.a) {q : ℤ} (hq : 0 ≤ q) (θ : ℝ) :
    (tinyArc q p).val (cos θ) ≤ arcMass p θ (smallAngle q) := by
  let Q := widthUnit
  let S := 2*q*Q
  let T := Q^2-q^2
  let D := Q^2+q^2
  have hD : 0 < D := by
    have hQ : 0 < Q := by decide
    unfold D
    positivity
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hc : cos (smallAngle q) = (T:ℝ)/D := by
    unfold D T Q
    push_cast
    exact (chart_fractions q).1
  have hs : sin (smallAngle q) = (S:ℝ)/D := by
    unfold D S Q
    push_cast
    exact (chart_fractions q).2
  have h0 := floor_const q p hq hp
  have h1 := floor_mode (n:=p.b*S) hD
    (a:=(p.b:ℝ)*sin (smallAngle q)) (by rw [hs]; push_cast; ring) θ
  have h2 := floor_mode (n:=p.c*S*T) (k:=D^2) (by positivity)
    (a:=(p.c:ℝ)*sin (smallAngle q)*cos (smallAngle q))
    (by rw [hs,hc]; push_cast; field_simp) (2*θ)
  have h3 := floor_mode (n:=p.d*S*(4*T^2-D^2)) (k:=3*D^3) (by positivity)
    (a:=(p.d:ℝ)*sin (smallAngle q)*(4*(cos (smallAngle q))^2-1)/3)
    (by rw [hs,hc]; push_cast; field_simp) (3*θ)
  rw [cos_two_mul] at h2
  rw [cos_three_mul] at h3
  rw [arc_formula]
  simp only [Cubic.val,tinyArc,Int.cast_sub,Int.cast_ofNat]
  dsimp only [S,T,D,Q] at h1 h2 h3
  linarith only [h0,h1,h2,h3]

end PlanarLJ.RealCheck
