import LJ.WindowCore

/-!
Continuum witness, independent of the choice of a complete ordered field.
Use the same coordinates as WindowCore. Units (u,v) correspond to physical
coordinates (u/2, √3 v/2). We now take tubes of fixed physical radius 1.
-/
namespace PlanarLJ.Window
open Std Lean.Grind
variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def embed {F : Type u} [CommRing F] : Nat → F
  | 0 => 0
  | n+1 => embed n + 1

theorem floorColumn (m : Nat) (x : R) (hx : 0 ≤ x) (hu : x < 2 * (embed m:R)) :
    ∃ k : Nat, k < m ∧ 2 * (embed k:R) ≤ x ∧ x < 2 * (embed k:R)+2 := by
  induction m with
  | zero => rw [embed] at hu; grind
  | succ m ih =>
    rw [embed] at hu
    by_cases h : x < 2*(embed m:R)
    · obtain ⟨k,hk,hl,hh⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt hk,hl,hh⟩
    · exact ⟨m,Nat.lt_succ_self m, by grind, by grind⟩

theorem embedGeOne (m : Nat) : (1:R) ≤ embed (m+1) := by
  induction m with
  | zero => simp only [embed]; grind
  | succ m ih => rw [embed]; grind

/-- The point projects vertically into the segment, and its horizontal
    distance to the segment is less than 1, expressed in doubled units. -/
def insideTube (m k : Nat) (x y : R) : Prop :=
  0 ≤ y ∧ y ≤ 2 * (embed m:R) ∧
  -2 < x - 2 * (embed k:R) ∧ x - 2 * (embed k:R) < 2

def longTubeSet (m : Nat) (x y : R) : Prop :=
  ∃ k : Nat, k < m ∧ emptyDiameter m k ∧
  10000 * d4 (p false m k 0) (p true m k 0) > 4 * 131^2 ∧
  insideTube m k x y

/-- A rectangle of physical width m and height √3 m is covered. -/
theorem rectangleCover (m : Nat) (x y : R)
    (hx : 0 ≤ x) (hxx : x < 2 * (embed m:R))
    (hy : 0 ≤ y) (hyy : y < 2 * (embed m:R)) : longTubeSet m x y := by
  obtain ⟨k,hk,hl,hr⟩ := floorColumn m x hx hxx
  refine ⟨k,hk,allEmpty m k hk,exceedsLongThreshold m k (by omega),?_⟩
  unfold insideTube
  grind

/-- Positive root of 3 exceeds 1. -/
theorem rootLower {s : R} (hp : 0 < s) (hs : s*s = 3) : 1 < s := by
  apply Classical.byContradiction
  intro hn
  have hu : s ≤ 1 := by grind
  have h := OrderedRing.mul_le_mul_of_nonneg_right hu (Preorder.le_of_lt hp)
  grind

/-- A set cannot have vanishing normalized area if, for every positive m,
    it contains a rectangle with twice its area greater than N = 2m².
    The definition uses rectangle content only and requires no measure library. -/
def smallRectangles (S : Nat → R → R → Prop) : Prop :=
  ∀ d : R, 0 < d → ∃ M : Nat, ∀ m : Nat, m ≥ M → ∀ a b : R, 0 < a → 0 < b →
    (∀ x y : R, 0 ≤ x → x < a → 0 ≤ y → y < b → S m x y) →
    d * (a*b) < 2*(embed m:R)*(embed m:R)

/-- In the chart dU dV, the area element is (√3/4)dU dV.
    A fixed factor on d makes no difference to the quantified statement. -/
theorem notSmall : ¬ smallRectangles (R := R) longTubeSet := by
  intro h
  obtain ⟨M,hm⟩ := h 1 (by grind)
  have hge := embedGeOne (R := R) M
  have hp : 0 < 2 * (embed (M+1):R) := by grind
  have hbad := hm (M+1) (by omega) _ _ hp hp (rectangleCover (M+1))
  have hsq := OrderedRing.mul_pos hp hp
  have heq : (2 * (embed (M+1):R)) * (2 * embed (M+1)) =
     2 * (2 * embed (M+1) * embed (M+1)) := by grind
  grind

theorem physicalLower {s : R} (hp : 0 < s) (hs : s*s = 3) (m : Nat) :
    2 * embed (m+1) * embed (m+1) <
      2 * (s * embed (m+1) * embed (m+1)) := by
  have hge := embedGeOne (R := R) m
  have hmp : 0 < (embed (m+1):R) := by grind
  have h := OrderedRing.mul_lt_mul_of_pos_right
    (OrderedRing.mul_lt_mul_of_pos_right (rootLower hp hs) hmp) hmp
  grind

end PlanarLJ.Window
