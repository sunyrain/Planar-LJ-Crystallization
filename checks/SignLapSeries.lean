import SignLapJet
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Laplace

/-- Strip the common exponential during the recursion. This gives a
real recurrence with only one transcendental evaluation per centre. -/
def reducedJ (B : Bulk ℝ) (p : ℤ) (j : ℕ) (s : ℝ) :=
  wJ B p j s / Real.exp ((rate-qScale B)*s)

theorem reduced_zero (B : Bulk ℝ) (p : ℤ) (s : ℝ) :
    reducedJ B p 0 s = M p (qScale B*s) := by
  rw [reducedJ,wJ_zero,mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

variable {B : Bulk ℝ} {s : ℝ} {a : BallR} {depth : ℕ}

theorem reduced_step (hb : B.correct) (p : ℤ) (j : ℕ) (hs : 0 < s) :
    reducedJ B p (j+1) s =
      ((rate*s+↑(p+1-j : ℤ))*reducedJ B p j s +
       (j:ℝ)*(rate*reducedJ B p (j-1) s) - (rate-qScale B)^j) / s := by
  rw [eq_div_iff hs.ne']
  simp only [reducedJ,Int.cast_sub,Int.cast_add,Int.cast_one,Int.cast_natCast]
  rw [div_mul_eq_mul_div,mul_comm _ s,wJ_step hb p j hs]
  field_simp
  ring

def rhoB := πB.mul σB
def edgeB := rhoB.sub qScaleB

theorem rho_ok : rhoB.Holds rate := pi_ok.mul sigma_ok
theorem edge_ok (hb : B.correct) : edgeB.Holds (rate-qScale B) := rho_ok.sub (qScale_ok hb)

/-- Current and preceding derivatives, after removal of the common exponential.
At order zero the preceding entry has multiplier zero. -/
def reducePair (p : ℤ) (a u : BallR) : ℕ → BallR × BallR
  | 0 => (u,u)
  | j+1 =>
    let v := reducePair p a u j
    let d := (rhoB.mul a).add (BallR.exactInt (p+1-j))
    (((((d.mul v.1).add ((rhoB.mul v.2).smul j)).sub (edgeB.power j)).div a),v.1)

theorem pair_ok (hb : B.correct) (p : ℤ) (j : ℕ) (hs : 0 < s) (ha : a.Holds s)
    (he : a.apart = true) {u : BallR} (hu : u.Holds (M p (qScale B*s))) :
    (reducePair p a u j).1.Holds (reducedJ B p j s) ∧
    (reducePair p a u j).2.Holds (reducedJ B p (j-1) s) := by
  induction j with
  | zero =>
    rw [Nat.zero_sub,reduced_zero]
    exact ⟨hu,hu⟩
  | succ j ih =>
    rw [Nat.add_sub_cancel,reduced_step hb p j hs]
    have hd := (rho_ok.mul ha).add (BallR.int (p+1-j))
    exact ⟨(((hd.mul ih.1).add ((rho_ok.mul ih.2).smul j)).sub ((edge_ok hb).power j)).div ha he,
      ih.1⟩

def initMoment (p : ℤ) (a : BallR) (depth : ℕ) := momentB p (qScaleB.mul a) depth

theorem init_ok (hb : B.correct) (p : ℤ) (hs : 0 < s) (ha : a.Holds s)
    (he : (initMoment p a depth).1 = true) :
    (initMoment p a depth).2.Holds (M p (qScale B*s)) :=
  moment_ok _ (mul_pos (qScale_pos hb) hs) ((qScale_ok hb).mul ha) he

end Laplace

end Interpolation

end PlanarLJ.Spectral
