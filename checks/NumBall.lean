import SpecGrid
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- Signed fixed-point midpoint and nonnegative radius, in units of 10⁻⁵⁰.
All operations below reduce to integer arithmetic. -/
structure BallR where
  c : ℤ
  r : ℕ
  deriving DecidableEq

namespace BallR

def scale : ℕ := 10^50

theorem positive : (0:ℝ) < scale := by norm_num [scale]

def Holds (a : BallR) (x : ℝ) : Prop := |x*scale - (a.c:ℝ)| ≤ a.r

def exactInt (i : ℤ) : BallR := ⟨i*scale,0⟩
def constant (i : ℕ) : BallR := exactInt i
def frac (i k : ℕ) : BallR := ⟨(i*scale/k : ℕ),1⟩
def neg (a : BallR) : BallR := ⟨-a.c,a.r⟩
def add (a b : BallR) : BallR := ⟨a.c+b.c,a.r+b.r⟩
def sub (a b : BallR) := a.add b.neg
def mag (a : BallR) := a.c.natAbs + a.r
def abs (a : BallR) : BallR := ⟨a.c.natAbs,a.r⟩
def widen (a : BallR) (t : ℕ) : BallR := ⟨a.c,a.r+t⟩
def inside (a b : BallR) : Bool := decide ((a.c-b.c).natAbs + a.r ≤ b.r)
def lo (a : BallR) := a.c - (a.r:ℤ)
def hi (a : BallR) := a.c + (a.r:ℤ)
def above (a b : BallR) : Bool := decide (b.hi ≤ a.lo)
def pos (a : BallR) : Bool := decide (0 < a.lo)

theorem int (i : ℤ) : (exactInt i).Holds i := by simp [Holds,exactInt]

theorem nat (n : ℕ) : (constant n).Holds n := by simpa [constant] using int n

theorem zero : (constant 0).Holds 0 := by simpa using nat 0
theorem one : (constant 1).Holds 1 := by simpa using nat 1

theorem floor_bounds (m : ℕ) {k : ℕ} (hk : 0 < k) :
    (↑(m/k):ℝ)*k ≤ m ∧ (m:ℝ) ≤ (↑(m/k)+1:ℝ)*k := by
  have h : m ≤ (m/k+1)*k := by
    rw [add_mul,one_mul,mul_comm (m/k)]
    exact (Nat.div_add_mod m k).symm.trans_le (Nat.add_le_add_left (Nat.mod_lt m hk).le _)
  exact ⟨by exact_mod_cast Nat.div_mul_le_self m k,by exact_mod_cast h⟩

theorem ratio (i : ℕ) {k : ℕ} (hk : 0 < k) : (frac i k).Holds (i/(k:ℝ)) := by
  have h := floor_bounds (i*scale) hk
  have hk' : (0:ℝ) < k := by positivity
  simp only [Holds,frac,Int.cast_natCast,Nat.cast_one,div_mul_eq_mul_div,abs_le]
  rw [← Nat.cast_mul]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hk']; linarith [h.1]
  rw [sub_le_iff_le_add,div_le_iff₀ hk']; linarith [h.2]

variable {a b : BallR} {x y : ℝ}

theorem Holds.neg (h : a.Holds x) : a.neg.Holds (-x) := by
  simpa only [Holds,BallR.neg,Int.cast_neg,neg_mul,neg_sub_neg,abs_sub_comm (a.c:ℝ)] using h

theorem Holds.add (h : a.Holds x) (k : b.Holds y) : (a.add b).Holds (x+y) := by
  simp only [Holds,BallR.add,Int.cast_add,Nat.cast_add,add_mul,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem Holds.sub (h : a.Holds x) (k : b.Holds y) : (a.sub b).Holds (x-y) :=
  h.add k.neg

theorem Holds.abs (h : a.Holds x) : a.abs.Holds |x| := by
  simp only [Holds,BallR.abs,Int.cast_natAbs,Int.cast_abs,Int.cast_id]
  rw [← abs_of_nonneg positive.le,← abs_mul]
  exact (abs_abs_sub_abs_le _ _).trans h

theorem Holds.magnitude (h : a.Holds x) : |x| * scale ≤ a.mag := by
  have hm := abs_le.mp h.abs
  simp only [BallR.abs,mag,Int.cast_natCast,Nat.cast_add] at hm ⊢
  linarith only [hm.2]

theorem Holds.expand (h : a.Holds x) {t : ℕ} (he : |y-x| * scale ≤ t) :
    (a.widen t).Holds y := by
  simp only [Holds,widen,Nat.cast_add]
  have hu : |(y-x)*scale| ≤ t := by rwa [abs_mul,abs_of_pos positive]
  rw [show y*scale-(a.c:ℝ) = (x*scale-a.c)+(y-x)*scale by ring]
  exact (abs_add_le _ _).trans (add_le_add h hu)

theorem Holds.cover (h : a.Holds x) (he : a.inside b = true) : b.Holds x := by
  have hi := of_decide_eq_true he
  have hu : |(a.c:ℝ)-b.c| + a.r ≤ (b.r:ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hi
    simpa only [Nat.cast_add,Int.cast_natAbs,Int.cast_abs,Int.cast_sub] using this
  rw [Holds,show x*scale-(b.c:ℝ) = ((a.c:ℝ)-b.c)+(x*scale-a.c) by ring]
  exact (abs_add_le _ _).trans ((add_le_add le_rfl h).trans hu)

theorem Holds.edges (h : a.Holds x) : (a.lo:ℝ) ≤ x*scale ∧ x*scale ≤ (a.hi:ℝ) := by
  simp only [lo,hi,Int.cast_sub,Int.cast_add,Int.cast_natCast]
  have := abs_le.mp h
  constructor <;> linarith only [this]

theorem Holds.le (h : a.Holds x) (k : b.Holds y) (he : b.above a = true) : x ≤ y :=
  le_of_mul_le_mul_right
    (h.edges.2.trans ((Int.cast_le.mpr (of_decide_eq_true he)).trans k.edges.1)) positive

theorem Holds.pos (h : a.Holds x) (he : a.pos = true) : 0 < x := by
  have ht : (0:ℝ) < a.lo := by exact_mod_cast (show 0 < a.lo from of_decide_eq_true he)
  exact pos_of_mul_pos_left (ht.trans_le h.edges.1) positive.le

end BallR

end Interpolation

end PlanarLJ.Spectral
