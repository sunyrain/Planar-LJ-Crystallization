import SignBendForm
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation


namespace Bend

open Laplace

/-- Integer Newton steps only propose the two endpoints. Their squares
are checked against the input interval in the same fixed-point units. -/
def root (a : BallR) : BallR :=
  let l := BallR.rootGuess (a.lo.toNat*BallR.scale) 8 - 1
  let r := a.upperRoot
  ⟨(l+r:ℕ)/2,(r-l)/2+2⟩

def rootOK (a : BallR) :=
  let z := root a
  decide (0 < z.lo ∧ z.lo^2 ≤ a.lo * (BallR.scale:ℤ) ∧
    a.hi * (BallR.scale:ℤ) ≤ z.hi^2)

variable {a c : BallR} {s m : ℝ}

theorem root_ok (hs : 0 < s) (ha : a.Holds s) (he : rootOK a = true) :
    (root a).Holds (Real.sqrt s) := by
  obtain ⟨hl,h₁,h₂⟩ := of_decide_eq_true he
  have hp : (0:ℝ) < (root a).lo := by exact_mod_cast hl
  have hi : ((root a).lo:ℝ) ≤ (root a).hi := by
    simp only [BallR.lo,BallR.hi,Int.cast_add,Int.cast_sub,Int.cast_natCast]
    linarith [Nat.cast_nonneg (α := ℝ) (root a).r]
  have hy : 0 ≤ Real.sqrt s * BallR.scale :=
    mul_nonneg (Real.sqrt_nonneg _) BallR.positive.le
  have hu : ((root a).lo:ℝ)^2 ≤ (a.lo:ℝ)*BallR.scale := by exact_mod_cast h₁
  have hv : (a.hi:ℝ)*BallR.scale ≤ ((root a).hi:ℝ)^2 := by exact_mod_cast h₂
  have hx : (Real.sqrt s * BallR.scale)^2 = s*BallR.scale*BallR.scale := by
    rw [mul_pow,Real.sq_sqrt hs.le,sq,mul_assoc]
  have hl' := le_of_sq_le_sq (hu.trans
    ((mul_le_mul_of_nonneg_right ha.edges.1 BallR.positive.le).trans hx.ge)) hy
  have hr' := le_of_sq_le_sq (hx.le.trans
    ((mul_le_mul_of_nonneg_right ha.edges.2 BallR.positive.le).trans hv)) (hp.le.trans hi)
  simp only [BallR.lo,BallR.hi,Int.cast_add,Int.cast_sub,Int.cast_natCast] at hl' hr'
  rw [BallR.Holds,abs_le]
  constructor <;> linarith only [hl',hr']

def charge (c a : BallR) : Form :=
  ⟨((c.smul 216).sub ((root c).smul 630)).add (BallR.constant 432),
    (BallR.constant 216).sub ((BallR.constant 315).div (root a))⟩

theorem charge_ok (hm : c.Holds m) (hp : ∀ x ∈ Set.uIcc m s, 0 < x)
    (ha : ∀ x ∈ Set.uIcc m s, a.Holds x)
    (hc : rootOK c = true) (hr : rootOK a = true) (hi : (root a).apart = true) :
    (charge c a).Holds (s-m) (36*(6*s-35/2*Real.sqrt s+12)) := by
  have ht := root_ok (hp m Set.left_mem_uIcc) hm hc
  rw [show 36*(6*s-35/2*Real.sqrt s+12) = 216*s-630*Real.sqrt s+432 by ring]
  apply Form.mean (f := fun x => 216*x-630*Real.sqrt x+432)
    (g := fun x => 216-315/Real.sqrt x)
  · intro x hx
    have hx' := hp x hx
    apply (((hasDerivAt_id' x).const_mul 216).sub
      ((Real.hasDerivAt_sqrt hx'.ne').const_mul 630) |>.add_const 432).congr_deriv
    field_simp
    ring
  · simpa only [Nat.cast_ofNat] using
      ((hm.smul 216).sub (ht.smul 630)).add (BallR.nat 432)
  intro x hx
  simpa only [Nat.cast_ofNat] using
    (BallR.nat 216).sub ((BallR.nat 315).div (root_ok (hp x hx) (ha x hx) hr) hi)

def weight (c a : BallR) : Form :=
  ⟨(c.power 5).mul ((rhoB.neg.mul c).exp),
    ((a.power 4).mul ((BallR.constant 5).sub (rhoB.mul a))).mul ((rhoB.neg.mul a).exp)⟩

theorem weight_ok (hm : c.Holds m) (hp : ∀ x ∈ Set.uIcc m s, x ∈ Set.Icc (0:ℝ) 30)
    (ha : ∀ x ∈ Set.uIcc m s, a.Holds x) :
    (weight c a).Holds (s-m) (s^5*Real.exp (-rate*s)) := by
  have he (x : ℝ) (hx : x ∈ Set.uIcc m s) : |-rate*x| ≤ 512 := by
    rw [abs_mul,abs_neg,abs_of_nonneg rate_range.1,abs_of_nonneg (hp x hx).1]
    exact (mul_le_mul rate_range.2 (hp x hx).2 (hp x hx).1 (by norm_num)).trans (by norm_num)
  apply Form.mean (f := fun x => x^5*Real.exp (-rate*x))
    (g := fun x => x^4*(5-rate*x)*Real.exp (-rate*x))
  · intro x _
    apply (((hasDerivAt_id' x).pow 5).fun_mul
      (((hasDerivAt_id' x).const_mul (-rate)).exp)).congr_deriv
    norm_num
    ring
  · exact (hm.power 5).mul ((rho_ok.neg.mul hm).exp (he m Set.left_mem_uIcc))
  intro x hx
  have ht := ha x hx
  simpa only [Nat.cast_ofNat] using
    ((ht.power 4).mul ((BallR.nat 5).sub (rho_ok.mul ht))).mul
      ((rho_ok.neg.mul ht).exp (he x hx))

end Bend

end Interpolation

end PlanarLJ.Spectral
