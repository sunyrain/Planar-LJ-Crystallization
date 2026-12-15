import DirectionalCap
import Mathlib.Analysis.Real.Pi.Bounds
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

/-- The value used for the equal-parameter comparison in the surface estimate. -/
def cSix : ℝ :=
  Real.sqrt (1/4 + (Real.pi/3-Real.sqrt 3/2)^2) / (2*Real.pi)

theorem cSix_bound : 0 < cSix ∧ cSix < 84641/10^6 := by
  have hπ := Real.pi_pos
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h4 := Real.sqrt_nonneg 3
  have hx : (0:ℝ) ≤ Real.pi/3-Real.sqrt 3/2 := by nlinarith
  have hy : Real.pi/3-Real.sqrt 3/2 ≤ 3.141593/3-0.866025 := by nlinarith
  have hz := pow_le_pow_left₀ hx hy 2
  unfold cSix
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [Real.sqrt_lt (by positivity) (by positivity)]
  nlinarith only [hz, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.141592) h1.le 2]

theorem exterior_price {M : ℝ} (hM : M ≤ 7179/5000) :
    cSix*M < 35/288 :=
  (mul_le_mul_of_nonneg_left hM cSix_bound.1.le).trans_lt (by linarith only [cSix_bound.2])

theorem exterior_price_body {B : Bulk ℝ} (hb : B.correct) {c : Pt → ℝ}
    (hc : CellLaw B Real.sqrt c) (ne : ∃ x, wulff c x) :
    cSix*circumRadius c < 35/288 :=
  exterior_price (circumradius_cap hb hc ne).2.le

/-- The atomic and geometric estimates are the explicit analytic inputs.
The geometric deficit and the vacuum contribution are both retained. -/
theorem sharp_margin {σ P T v e M : ℝ}
    (ht : 0 ≤ T) (hM : M ≤ 7179/5000)
    (atomic : P + T/6 + v ≤ e) (geometric : σ ≤ P + cSix*M*T) :
    σ + 13*T/288 + v ≤ e ∧ (0 < T → σ + 13*T/288 + v < e) := by
  have h := exterior_price hM
  constructor
  · linarith [mul_le_mul_of_nonneg_right h.le ht]
  · intro hp
    linarith [mul_lt_mul_of_pos_right h hp]

theorem sharp_margin_body {B : Bulk ℝ} (hb : B.correct) {c : Pt → ℝ}
    (hc : CellLaw B Real.sqrt c) (ne : ∃ x, wulff c x) {σ P T v e : ℝ}
    (ht : 0 ≤ T) (atomic : P + T/6 + v ≤ e)
    (geometric : σ ≤ P + cSix*circumRadius c*T) :
    σ + 13*T/288 + v ≤ e ∧ (0 < T → σ + 13*T/288 + v < e) :=
  sharp_margin ht (circumradius_cap hb hc ne).2.le atomic geometric

/-- Stability of the equality case with an explicit modulus. -/
theorem deficit_control {σ P T v e M d : ℝ} (ht : 0 ≤ T) (hv : 0 ≤ v)
    (hM : M ≤ 7179/5000) (atomic : P+T/6+v ≤ e)
    (geometric : σ ≤ P+cSix*M*T) (near : e ≤ σ+d) :
    13*T/288 + v ≤ d ∧ T ≤ (288/13)*(d-v) ∧ v ≤ d ∧
    σ-35*(d-v)/13 ≤ P ∧ P ≤ σ+d-v ∧ σ ≤ e := by
  have h := (sharp_margin ht hM atomic geometric).1
  have h' := mul_le_mul_of_nonneg_right (exterior_price hM).le ht
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem rigidity_at_zero {σ P T v e M : ℝ} (ht : 0 ≤ T) (hv : 0 ≤ v)
    (hM : M ≤ 7179/5000) (atomic : P+T/6+v ≤ e)
    (geometric : σ ≤ P+cSix*M*T) (near : e ≤ σ) :
    T = 0 ∧ v = 0 ∧ P = σ ∧ e = σ := by
  obtain ⟨_,h1,h2,h3,h4,h5⟩ :=
    deficit_control ht hv hM atomic geometric (d:=0) (by linarith)
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- Scalar part of the general-law cut in G.3. -/
theorem law_cut {σ S H T d : ℝ} (hh : 0 ≤ H)
    (h : H+13*T/288 ≤ d) (coarea : σ*S ≤ 2*H+2*(7179/5000)*T) :
    (8125/516888)*σ*S ≤ d := by linarith

/-- Simultaneous cut, for a finite law with minimum separation r. -/
theorem finite_cut {σ L H T d r : ℝ} (hh : 0 ≤ H)
    (hr : 0 < r) (hr' : r ≤ 2) (h : H+13*T/288 ≤ d)
    (split : σ*L ≤ H+(2*(7179/5000)/r-35/288)*T) :
    (13*r/(288*2*(7179/5000)-35*r))*σ*L ≤ d := by
  have hp : 0 < 288*2*(7179/5000)-35*r := by linarith
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hp]
  have hl := mul_le_mul_of_nonneg_left split hr.le
  have he : r*(2*(7179/5000)/r)*T = (2*(7179/5000))*T := by field_simp
  linarith only [hl,he,mul_le_mul_of_nonneg_left h hp.le,
    mul_le_mul_of_nonneg_right hr' hh,hh]

end PlanarLJ.RealCheck
