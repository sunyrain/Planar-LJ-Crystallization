import WindowAudit.SectorDistance

/-! Finite scalar consequences in Appendices F and G. No convergence of
    configurations or laws is built into these statements. -/

noncomputable section
namespace WindowAudit

theorem mixture_levels {D H T L : ℝ} (h0 : 0 ≤ H) (h1 : H+T/24 ≤ D)
    (cuts : L ≤ 2*H + 2*(22/15)*T) : 5/352*L ≤ D := by linarith

theorem mixture_finite {D H T L r : ℝ} (h0 : 0 ≤ H) (h1 : H+T/24 ≤ D)
    (hr : 0 < r) (hr' : r ≤ 2) (cuts : L ≤ H+(2*(22/15)/r-1/8)*T) :
    5*r/(352-15*r)*L ≤ D := by
  have hc := mul_le_mul_of_nonneg_left cuts hr.le
  have hR : r*(H+(2*(22/15)/r-1/8)*T) = r*H+(44/15-r/8)*T := by field_simp; ring
  rw [hR] at hc
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
  have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 352-15*r by linarith)
  linarith only [hm,hc,h0,mul_le_mul_of_nonneg_right hr' h0]

theorem opposite_mixture : 5*(2:ℝ)/(352-15*2) = 5/161 := by norm_num

/-- The new extremal test. The geometric input to the first identity is
    q=v+w*t2, p=v-u*t1 with unit tangents. -/
theorem cap_saving (x y a b c d u w : ℝ) (h1 : a^2+b^2 = 1) (h2 : c^2+d^2 = 1) :
    (w^2-u^2)/2 + x*(w*c+u*a) + y*(w*d+u*b) =
    ((x+w*c)^2+(y+w*d)^2-((x-u*a)^2+(y-u*b)^2))/2 := by
  linear_combination u^2/2*h1 - w^2/2*h2

/-- At v=(1,0) the adjacent tangents are (1/2,b), (-1/2,b).
    This checks the unit normalization and the ratio of the limiting test,
    given the corner estimate obtained in G.1. -/
theorem hexagon_corner (b κ : ℝ) (hb : b^2 = 3/4)
    (cap : max |1*(1/2:ℝ)+0*b| |1*(-1/2:ℝ)+0*b| / 6 ≤ κ) :
    (1/2:ℝ)^2+b^2 = 1 ∧ (-1/2:ℝ)^2+b^2 = 1 ∧ 1/12 ≤ κ := by
  norm_num [hb] at cap ⊢
  exact cap

theorem sector_relative_accuracy : sectorK < (1+16/1000)*(1/12) := by
  have hπ := Real.pi_gt_d4
  have h3 : (1732:ℝ)/1000 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h0 : 0 ≤ angleError := by linarith [angleError_bounds.1]
  have h1 : angleError ≤ 1812/10000 := by
    unfold angleError
    linarith [Real.pi_lt_d4]
  unfold sectorK
  rw [div_lt_iff₀ (by positivity), Real.sqrt_lt (by unfold sectorSq; positivity) (by positivity)]
  have h2 := pow_le_pow_left₀ h0 h1 2
  have h3' := pow_le_pow_left₀ (by norm_num) hπ.le 2
  unfold sectorSq
  nlinarith

/-- For the small fragment, loss of a fixed number of macroscopic units
    leads to two almost minimizers at their own cardinalities. -/
theorem split_gaps {B g u d₁ d₂ Bk : ℝ}
    (h0 : 0 ≤ d₁) (h1 : 0 ≤ d₂) (h2 : g ≤ B) (h3 : B ≤ Bk)
    (h4 : g = Bk+d₁+d₂+u) : d₁ ≤ -u ∧ d₂ ≤ -u ∧ Bk-g ≤ -u := by
  exact ⟨by linarith,by linarith,by linarith⟩

theorem split_ratio {Bk h C k N : ℝ} (hn : 0 < N) (hk : 0 < k)
    (hu : Bk-h ≤ C*k/N^2) : N^2/k*(Bk-h) ≤ C := by
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ N^2/k)).trans_eq ?_
  field_simp

theorem strain_columns {s t h q r : ℝ} (hs : |s*h| ≤ 1)
    (hp : |(1+t*h) - q*(1+s*h)| ≤ r) (hm : |(1-t*h) - q*(1-s*h)| ≤ r) :
    |(t-s)*h| ≤ r := by
  obtain ⟨a,b⟩ := abs_le.mp hs
  obtain ⟨p₁,p₂⟩ := abs_le.mp hp
  obtain ⟨m₁,m₂⟩ := abs_le.mp hm
  have h1 : 0 ≤ 1-s*h := by linarith
  have h2 : 0 ≤ 1+s*h := by linarith
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left p₁ h1, mul_le_mul_of_nonneg_left m₂ h2]
  · linarith only [mul_le_mul_of_nonneg_left p₂ h1, mul_le_mul_of_nonneg_left m₁ h2]

end WindowAudit
