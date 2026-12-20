import CapEarsDraw
import CapStrain

open PlanarLJ.Model PlanarLJ.Analysis PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Flux
variable {x y z : ℂ}

/-- The seventh powers cancel to second order for an algebraic reason:
the second elementary symmetric polynomial occurs squared. -/
theorem seventh_identity (h : x+y+z = 0) :
    x^7+y^7+z^7 = 7*(x*y+y*z+z*x)^2*(x*y*z) := by
  rw [show z = -(x+y) by linear_combination h]
  ring

theorem seventh_variance (h : x+y+z = 0) :
    2*‖x*y+y*z+z*x‖^2 =
      3*(dev x^2+dev y^2+dev z^2) - (dev x+dev y+dev z)^2 := by
  rw [show z = -(x+y) by linear_combination h]
  simp only [dev,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im]
  ring

theorem seventh_estimate (h : x+y+z = 0) (hx : ‖x‖ ≤ 102/100) (hy : ‖y‖ ≤ 102/100)
    (hz : ‖z‖ ≤ 102/100) :
    ‖x^7+y^7+z^7‖ ≤ 56/5*(dev x^2+dev y^2+dev z^2) := by
  have hxy := mul_le_mul hx hy (norm_nonneg _) (by norm_num)
  have hu := mul_le_mul hxy hz (norm_nonneg _) (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hu (show 0 ≤ 7*‖x*y+y*z+z*x‖^2 by positivity)
  rw [seventh_identity h,norm_mul,norm_mul,norm_pow,norm_mul,norm_mul,
    show ‖(7:ℂ)‖ = 7 by norm_num]
  linarith only [hm,seventh_variance h,sq_nonneg (dev x+dev y+dev z),
    sq_nonneg ‖x*y+y*z+z*x‖]

end Flux

namespace Push
variable {X : Config ℝ} {a b c : Pt}

def seventh (a b : Pt) := (asComplex b-asComplex a)^7

theorem seventh_neg (a b : Pt) : seventh b a = -seventh a b := by
  unfold seventh
  ring

theorem bond_upper (h : bond a b) : len a b ≤ 102/100 := by
  nlinarith only [h.2,len_sq a b]

theorem bond_dev (h : bond a b) :
    Flux.dev (asComplex b-asComplex a)^2 ≤ 5*penal Real.sqrt (d2 a b) := by
  have hp : 0 < d2 a b := by linarith only [h.1]
  have hu := bond_upper h
  have hl : 0 ≤ len a b := Real.sqrt_nonneg _
  have he := mul_le_mul (pow_le_pow_left₀ (add_nonneg hl zero_le_one)
    (add_le_add_right hu 1) 2) (pow_le_pow_left₀ hl hu 8) (by positivity) (by positivity)
  rw [Flux.dev,← len_complex,penal,← mul_div_assoc,le_div_iff₀ (by positivity)]
  change _ ≤ 5*(len a b-1)^2
  rw [← len_sq]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (len a b-1)),sq_nonneg (len a b-1)]

theorem seventh_good (hg : GoodTriple X a b c) :
    ‖seventh a b + seventh b c + seventh c a‖ ≤ 56*strain (a,b,c) := by
  obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := hg
  have hu {u v : Pt} (h : bond u v) : ‖asComplex v-asComplex u‖ ≤ 102/100 := by
    rw [← len_complex]
    exact bond_upper h
  have ht := Flux.seventh_estimate (by ring) (hu h₁) (hu h₂) (hu h₃)
  simp only [strain,seventh]
  linarith only [ht,bond_dev h₁,bond_dev h₂,bond_dev h₃]

/-- Both circulations are charged to the same strain already used in
the area comparison. -/
theorem good_circulations (hs : Loose X) (hg : GoodTriple X a b c) :
    ‖seventh a b + seventh b c + seventh c a‖ ≤ 56*strain (a,b,c) ∧
    ‖edgeFlux X a b + edgeFlux X b c + edgeFlux X c a‖ ≤ 104*strain (a,b,c) :=
  ⟨seventh_good hg,edgeFlux_good hs hg⟩

end Push
end PlanarLJ.Cap
