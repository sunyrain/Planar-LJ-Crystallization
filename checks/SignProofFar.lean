import SignProofError
import SignTrack
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- The three envelopes are evaluated once at a left endpoint. No
truncation of the unbounded ray is used. -/
def rayCheck (b cut : Bool) (j : ℕ) (a : BallR) (depth limit : ℕ) : Bool :=
  let l := lapBoundB b j a depth
  l.1 && decide (l.2.mag + (trigBoundB b cut j a).mag + (waveErrB a j).mag ≤ limit)

theorem rayCheck_ok {B : Bulk ℝ} {p : ProfileJet} (hb : B.correct) (hp : Tracks B p)
    (b cut : Bool) (j : ℕ) {x s : ℝ} {a : BallR} {depth limit : ℕ}
    (hj : j ≤ 2) (hx : 0 < x) (hu : x ≤ 30) (hs : x ≤ s) (ha : a.Holds x)
    (ht : rayCheck b cut j a depth limit = true) : |p b cut j s| ≤ BallR.grid limit := by
  simp only [rayCheck,Bool.and_eq_true_iff,decide_eq_true_eq] at ht
  have hl := lapBound_ok hb b j hx hs ha ht.1
  have hw := (hp b cut j s hj (hx.trans_le hs)).trans
    ((wave_anti j hs).trans (waveErr_ok hx.le hu ha j))
  have hv := trigBound_ok hb b cut j ((abs_of_pos hx).trans_le hu) hs ha
  have hh := (abs_add_le _ _).trans (add_le_add hl hv)
  have he := (abs_add_le _ _).trans (add_le_add hw hh)
  rw [sub_add_cancel] at he
  refine he.trans ?_
  rw [add_comm]
  simp only [BallR.grid,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ht.2) BallR.positive.le

private def farStart (late : Bool) :=
  if late then BallR.constant 23 else BallR.frac 29 2

private def farLimit (late : Bool) : ℕ :=
  if late then 116*10^43 else 23*10^46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem far_pass (b late : Bool) :
    rayCheck b true 2 (farStart late) 24 (farLimit late) = true := by
  cases late <;> cases b <;> decide +kernel

theorem far_check {B : Bulk ℝ} {p : ProfileJet} (hb : B.correct) (hp : Tracks B p)
    (b : Bool) (s : ℝ) (hs : 29/2 ≤ s) :
    -2*(if s < 23 then 0.00115 else 0.0000058) ≤ p b true 2 s := by
  split
  · have ha : (farStart false).Holds (29/2) := by
      norm_num [farStart,BallR.Holds,BallR.frac,BallR.scale]
    have ht := (abs_le.mp (rayCheck_ok hb hp b true 2 (by decide)
      (by norm_num) (by norm_num) hs ha (far_pass b false))).1
    convert ht using 1
    norm_num [BallR.grid,BallR.scale,farLimit]
  next h =>
    have ha : (farStart true).Holds 23 := by
      simpa only [Nat.cast_ofNat] using BallR.nat 23
    have ht := (abs_le.mp (rayCheck_ok hb hp b true 2 (by decide)
      (by norm_num) (by norm_num) (le_of_not_gt h) ha (far_pass b true))).1
    convert ht using 1
    norm_num [BallR.grid,BallR.scale,farLimit]

end Interpolation

end PlanarLJ.Spectral
