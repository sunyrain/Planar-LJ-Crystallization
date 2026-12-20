import SignProofShort
import SignProofError
import SignTrack
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Short

variable {B : Bulk ℝ} {p : ProfileJet}

/-- A point enclosure of the true jet, including the full wave error. -/
def pointB (b cut : Bool) (j : ℕ) (a : BallR) (depth : ℕ) :=
  ((lapJetB b j a depth).2.add (trigJetB b cut j a)).widen (waveErrB a j).mag

theorem point_ok (hb : B.correct) (hp : Tracks B p) (b cut : Bool) (j : ℕ)
    {x : ℝ} {a : BallR} {depth : ℕ} (hj : j ≤ 2) (hx : 0 < x) (hu : x ≤ 30)
    (ha : a.Holds x) (ht : (lapJetB b j a depth).1 = true) :
    (pointB b cut j a depth).Holds (p b cut j x) := by
  have hl := lapJet_ok hb b j hx ha ht
  have hw := (hp b cut j x hj hx).trans (waveErr_ok hx.le hu ha j)
  have hv := trigJet_ok hb b cut j ((abs_of_pos hx).trans_le hu) ha
  exact (hl.add hv).expand ((le_div_iff₀ BallR.positive).mp hw)

private def atB := BallR.frac 144 100
private def unitAt := unitB.mul (Laplace.rhoB.neg.mul atB).exp
private def valueAt := pointB false false 0 atB 48
private def slopeAt := pointB false false 1 atB 48
private def momentAt :=
  (((BallR.constant 1).sub (Laplace.rhoB.mul atB)).mul valueAt).add (atB.mul slopeAt)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem point_checked :
    (lapJetB false 0 atB 48).1 = true ∧ (lapJetB false 1 atB 48).1 = true ∧
    (unitAt.mul valueAt).above (BallR.frac 846 10000).neg = true ∧
    (unitAt.mul momentAt).above (BallR.frac 695 1000) = true ∧
    (BallR.frac 709 1000).above (unitAt.mul momentAt) = true := by
  decide +kernel

/-- Bounds on the value and slope at (6/5)² suffice for a supporting
line on the entire short interval. -/
theorem support_at (hb : B.correct) (hp : Tracks B p) :
    0.0367 ≤ margin B p 1.44 ∧ 0.135 ≤ tangent B p 1.44 ∧ tangent B p 1.44 ≤ 0.15 := by
  have hx : (0:ℝ) < 1.44 := by norm_num
  have hu : (1.44:ℝ) ≤ 30 := by norm_num
  have ha : atB.Holds 1.44 := by norm_num [atB,BallR.Holds,BallR.frac,BallR.scale]
  obtain ⟨hv,hd,h₀,h₁,h₂⟩ := point_checked
  have hv' := point_ok hb hp false false 0 (by decide) hx hu ha hv
  have hd' := point_ok hb hp false false 1 (by decide) hx hu ha hd
  have hc : (BallR.frac 846 10000).Holds 0.0846 := by
    norm_num [BallR.Holds,BallR.frac,BallR.scale]
  have hm : (BallR.frac 695 1000).Holds 0.695 := by
    norm_num [BallR.Holds,BallR.frac,BallR.scale]
  have hn : (BallR.frac 709 1000).Holds 0.709 := by
    norm_num [BallR.Holds,BallR.frac,BallR.scale]
  have he := (unit_ok hb).mul ((Laplace.rho_ok.neg.mul ha).exp
    (by rw [abs_le]; constructor <;> linarith only [rate_range.1,rate_range.2]))
  have hval := hc.neg.le (he.mul hv') h₀
  have hmoment := he.mul (((BallR.one.sub (Laplace.rho_ok.mul ha)).mul hv').add (ha.mul hd'))
  have hlow := hm.le hmoment h₁
  have hhigh := hmoment.le hn h₂
  have hs : Real.sqrt 1.44 = 1.2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  constructor
  · rw [margin,scaled,hs,Dcost]
    linarith only [hval]
  rw [tangent,slope,hs,Dcost]
  constructor <;> linarith only [hlow,hhigh]

end Short

end Interpolation

end PlanarLJ.Spectral
