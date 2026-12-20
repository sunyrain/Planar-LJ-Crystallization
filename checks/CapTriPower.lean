import CapPushGood
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Triangulation

open Push Classical
variable {X : Config ℝ} {w : Pt → ℝ} {a b c d : Pt}

/- Only heights are perturbed. All sites, rays and angles are kept
at their original positions, including collinear subdivisions. -/

def projection (a b d : Pt) := dot (csub b a) (csub d a)

def gap (w : Pt → ℝ) (a b d : Pt) :=
  d2 a b * (d2 a d + w d - w a) - projection a b d * (d2 a b + w b - w a)

def power (w : Pt → ℝ) (a b c d : Pt) :=
  turn a b c * (norm2 d + w d - (norm2 a + w a)) -
  turn a b d * (norm2 c + w c - (norm2 a + w a)) +
  turn a c d * (norm2 b + w b - (norm2 a + w a))

theorem turn_rev (a b c : Pt) : turn a b c = -turn a c b := by
  unfold turn cross
  ring

theorem turn_rot (a b c : Pt) : turn a b c = turn b c a := by
  simp only [turn,cross,csub]
  ring

theorem turn_flip (a b c : Pt) : turn b a c = -turn a b c := by
  rw [turn_rot b,turn_rev]

theorem gap_flip (w : Pt → ℝ) (a b c : Pt) : gap w b a c = gap w a b c := by
  simp only [gap,projection,d2,norm2,csub,dot]
  ring

theorem power_rot (w : Pt → ℝ) (a b c d : Pt) :
    power w a b c d = power w b c a d := by
  simp only [power,turn,cross,csub]
  ring

theorem power_rev (w : Pt → ℝ) (a b c d : Pt) :
    power w a b c d = -power w a b d c := by
  simp only [power,turn,cross]
  ring

theorem power_swap (w : Pt → ℝ) (a b c d : Pt) :
    power w a b c d = -power w a d c b := by
  simp only [power,turn,cross]
  ring

/- Cancel the free height of the supporting plane along the bisector. -/
set_option maxHeartbeats 800000 in
theorem wedge (w : Pt → ℝ) (a b c d : Pt) :
    turn a b c * gap w a b d - turn a b d * gap w a b c =
      d2 a b * power w a b c d := by
  simp only [gap,power,projection,turn,d2,norm2,dot,cross,csub]
  ring

theorem gap_zero (a b d : Pt) :
    gap 0 a b d = d2 a b * (d2 a d - projection a b d) := by
  simp only [gap,Pi.zero_apply]
  ring

theorem split_sq (a b d : Pt) :
    d2 b d = d2 a b + d2 a d - 2*projection a b d := by
  simp only [projection,d2,norm2,csub,dot]
  ring

theorem gram (a b d : Pt) :
    d2 a b*d2 a d = projection a b d ^ 2 + turn a b d ^ 2 := by
  simp only [turn,cross,projection,d2,norm2,csub,dot]
  ring

theorem clear_gap (hn : a ≠ b) (hs : d2 a b < d2 a d + d2 b d) :
    0 < gap 0 a b d := by
  rw [gap_zero]
  exact mul_pos (squarePos a b hn) (by linarith only [hs,split_sq a b d])

def pole (a b : Pt) (r : ℝ) : Pt :=
  ((a.1+b.1-r*(b.2-a.2))/2,(a.2+b.2+r*(b.1-a.1))/2)

theorem pole_gap (a b d : Pt) (r : ℝ) :
    d2 d (pole a b r) - d2 a (pole a b r) =
    d2 a d - projection a b d - r * turn a b d := by
  simp only [pole,projection,turn,cross,d2,csub,norm2,dot]
  ring

theorem pole_right (a b : Pt) (r : ℝ) :
    d2 a (pole a b r) = d2 b (pole a b r) := by
  apply (sub_eq_zero.mp _).symm
  rw [pole_gap]
  simp only [turn,cross,projection,d2,norm2,csub,dot]
  ring

theorem eq_chord (ha : leftOf a b c) (d : Pt) :
    let o := pole a b ((d2 a c - projection a b c) / turn a b c)
    turn a b c * (d2 d o - d2 a o) = power 0 a b c d := by
  have ht : 0 < turn a b c := ha
  dsimp only
  rw [pole_gap]
  field_simp
  simp only [power,Pi.zero_apply,projection,turn,cross,d2,norm2,csub,dot]
  ring

end Triangulation

end PlanarLJ.Cap
