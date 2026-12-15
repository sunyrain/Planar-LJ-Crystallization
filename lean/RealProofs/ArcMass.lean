import ArcPolynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
open Real
noncomputable section
namespace PlanarLJ.RealCheck

/-- Primitive of the nonnegative density p(cos θ). -/
def prim (p : Cubic) (θ : ℝ) :=
  p.a*θ + p.b*sin θ + (p.c:ℝ)/2*sin (2*θ) + (p.d:ℝ)/3*sin (3*θ)

def arcMass (p : Cubic) (θ φ : ℝ) := (prim p (θ+φ)-prim p (θ-φ))/2

theorem prim_deriv (p : Cubic) (θ : ℝ) : HasDerivAt (prim p) (p.val (cos θ)) θ := by
  have h := ((((hasDerivAt_id' θ).const_mul (p.a:ℝ)).add
    ((Real.hasDerivAt_sin θ).const_mul (p.b:ℝ))).add
    (((hasDerivAt_id' θ).const_mul 2).sin.const_mul ((p.c:ℝ)/2))).add
    (((hasDerivAt_id' θ).const_mul 3).sin.const_mul ((p.d:ℝ)/3))
  convert h using 1
  unfold Cubic.val
  rw [cos_two_mul,cos_three_mul]
  ring

theorem prim_mono {C : RingData} (hc : circleOK C = true) : Monotone (prim C.poly) := by
  apply monotone_of_deriv_nonneg (fun _ => (prim_deriv _ _).differentiableAt)
  intro θ
  rw [(prim_deriv C.poly θ).deriv]
  exact density_nonneg hc (neg_one_le_cos _) (cos_le_one _)

theorem prim_period (p : Cubic) (θ : ℝ) :
    prim p (θ+2*π) = prim p θ + 2*π*p.a := by
  rw [prim,prim, sin_add_two_pi,
    show 2*(θ+2*π) = 2*θ+2*π+2*π by ring,
    show 3*(θ+2*π) = 3*θ+2*π+2*π+2*π by ring]
  simp only [sin_add_two_pi]
  ring

theorem arc_mono {C : RingData} (hc : circleOK C = true) (θ : ℝ) :
    Monotone (arcMass C.poly θ) := by
  intro a b h
  unfold arcMass
  linarith only [prim_mono hc (show θ+a ≤ θ+b by linarith),prim_mono hc (show θ-b ≤ θ-a by linarith)]

theorem arc_pos {C : RingData} (hc : circleOK C = true) (θ : ℝ)
    {φ : ℝ} (hφ : 0 ≤ φ) : 0 ≤ arcMass C.poly θ φ := by
  unfold arcMass
  exact div_nonneg (sub_nonneg.mpr (prim_mono hc (by linarith))) (by norm_num)

theorem arc_formula (p : Cubic) (θ φ : ℝ) :
    arcMass p θ φ =
      p.a*φ + (p.b*sin φ)*cos θ + (p.c*sin φ*cos φ)*(2*(cos θ)^2-1) +
        (p.d*sin φ*(4*(cos φ)^2-1)/3)*(4*(cos θ)^3-3*cos θ) := by
  have h : sin (3*φ) = sin φ*(4*(cos φ)^2-1) := by
    rw [sin_three_mul]
    linarith only [congrArg (fun r : ℝ => r*sin φ) (sin_sq_add_cos_sq φ)]
  unfold arcMass prim
  simp only [mul_add,mul_sub,sin_add,sin_sub]
  rw [h,cos_three_mul θ,sin_two_mul φ,cos_two_mul θ]
  ring

theorem atan_lower {q : ℝ} (hq : 0 ≤ q) : q-q^3/3 ≤ arctan q := by
  let f (x : ℝ) := arctan x-x+x^3/3
  have hd (x : ℝ) : HasDerivAt f (x^4/(1+x^2)) x := by
    have h := ((Real.hasDerivAt_arctan x).sub (hasDerivAt_id' x)).add
      (((hasDerivAt_id' x).pow 3).div_const 3)
    convert h using 1
    field_simp
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg
    (fun x => (hd x).differentiableAt) (fun x => by rw [(hd x).deriv]; positivity)
  have h := hm hq
  unfold f at h
  rw [arctan_zero] at h
  linarith

theorem tan_chart (q : ℝ) :
    cos (2*arctan q) = (1-q^2)/(1+q^2) ∧ sin (2*arctan q) = 2*q/(1+q^2) := by
  have h : 0 < 1+q^2 := by positivity
  have hs : 0 < Real.sqrt (1+q^2) := Real.sqrt_pos.mpr h
  have he := Real.sq_sqrt h.le
  constructor
  · rw [cos_two_mul,cos_arctan,div_pow,he]
    field_simp
    ring
  · rw [sin_two_mul,sin_arctan,cos_arctan]
    field_simp
    rw [he]

end PlanarLJ.RealCheck
