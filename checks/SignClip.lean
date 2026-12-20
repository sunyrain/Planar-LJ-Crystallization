import SignTrack
import SignWaveTrial
import SignLapTaylor
import SignProofError
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- Endpoints in units of 10⁻⁸ make every midpoint exact on the
integer grid used by the interval arithmetic. -/
def markAt (n : ℕ) : ℝ := n / 10^8
def halfScale : ℕ := 5*10^41
def atB (n : ℕ) := BallR.exactGrid (n*10^42)
def midB (l r : ℕ) := BallR.exactGrid ((l+r)*halfScale)
def clip (l r : ℕ) : BallR := ⟨(↑(l+r:ℕ):ℤ)*halfScale,(r-l)*halfScale⟩

theorem mark_mono {l r : ℕ} : markAt l ≤ markAt r ↔ l ≤ r := by
  simp only [markAt,div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<10^8),Nat.cast_le]

theorem atB_ok (n : ℕ) : (atB n).Holds (markAt n) := by
  have he : markAt n = BallR.grid (n*10^42) := by
    unfold markAt BallR.grid BallR.scale
    push_cast
    ring
  rw [he]
  exact BallR.grid_ok _

theorem midB_ok (l r : ℕ) : (midB l r).Holds ((markAt l+markAt r)/2) := by
  have he : (markAt l+markAt r)/2 = BallR.grid ((l+r)*halfScale) := by
    unfold markAt BallR.grid BallR.scale halfScale
    push_cast
    ring
  rw [he]
  exact BallR.grid_ok _

theorem clip_ok {l r : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (markAt l) (markAt r)) :
    (clip l r).Holds s := by
  have h := mark_mono.mp (hs.1.trans hs.2)
  rw [BallR.Holds,abs_le]
  obtain ⟨hl,hr⟩ := hs
  unfold markAt at hl hr
  simp only [clip,halfScale,BallR.scale]
  push_cast
  rw [Nat.cast_sub h]
  constructor <;> linarith only [hl,hr]

structure Chart where
  b : Bool
  l : ℕ
  r : ℕ
  d : ℕ
  depth : ℕ
  deriving DecidableEq

namespace Chart
variable (C : Chart)

def center := (markAt C.l+markAt C.r)/2
def term (j : ℕ) :=
  let c := midB C.l C.r
  ((lapJetB C.b j c C.depth).2).add (trigJetB C.b false j c)
def error :=
  let a := atB C.l
  BallR.exactGrid ((lapBoundB C.b C.d a C.depth).2.mag + (trigBoundB C.b false C.d a).mag)

def check :=
  decide (0 < C.l ∧ C.l ≤ C.r ∧ C.r ≤ 3000000000 ∧ 2 < C.d) &&
    (lapJetB C.b 0 (midB C.l C.r) C.depth).1 &&
    (lapBoundB C.b C.d (atB C.l) C.depth).1

def jet (a : BallR) (j : ℕ) :=
  (taylorB (fun k => C.term (j+k)) C.error (C.d-j) (a.sub (midB C.l C.r))).widen
    (waveErrB (atB C.l) j).mag

end Chart

end Interpolation

end PlanarLJ.Spectral
