import LJ.Stress
/-! Alternative to Taylor's formula in E.2: exact changes of the
12–6 potential for outward shifts, including a signed remainder bound. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


def dropFactor (r : R) := 1-1/(1+r)^3

theorem dropLaw {r : R} (hr : 0 ≤ r) : (1+r)^3*(1-dropFactor r) = 1 := by
  have hd := cubePos (by grind : 0 < 1+r)
  have := divCancel 1 _ hd
  rw [dropFactor]
  grind

set_option maxHeartbeats 1200000 in
theorem dropBounds {r : R} (hr : 0 ≤ r) :
    0 ≤ dropFactor r ∧ dropFactor r ≤ 3*r ∧
    3*r - 6*r^2 ≤ dropFactor r ∧ 2*dropFactor r + (dropFactor r)^2 ≤ 6*r := by
  let q := dropFactor r
  let D := (1+r)^3
  have hp : 0 < D := cubePos (by grind)
  have hq : D*(1-q) = 1 := dropLaw hr
  have h2 := squareAlways r
  have h3 : 0 ≤ r^3 := by have := OrderedRing.mul_nonneg hr h2; grind
  have h4 : 0 ≤ r^4 := by have := OrderedRing.mul_nonneg hr h3; grind
  have h5 : 0 ≤ r^5 := by have := OrderedRing.mul_nonneg hr h4; grind
  have h6 : 0 ≤ r^6 := by have := OrderedRing.mul_nonneg hr h5; grind
  have h7 : 0 ≤ r^7 := by have := OrderedRing.mul_nonneg hr h6; grind
  change 0 ≤ q ∧ q ≤ 3*r ∧ 3*r-6*r^2 ≤ q ∧ 2*q+q^2 ≤ 6*r
  refine ⟨?_,?_,?_,?_⟩
  · apply posCancel hp
    rw [show D*q=D-1 by grind]
    unfold D
    grind
  · apply posCancel hp
    rw [show D*q=D-1 by grind]
    unfold D
    grind
  · apply posCancel hp
    rw [show D*q=D-1 by grind]
    unfold D
    grind
  · have h8 := congrArg (fun z : R => z^2) hq
    have h9 := congrArg (fun z : R => D*z) hq
    apply posCancel (OrderedRing.mul_pos hp hp)
    rw [show D*D*(2*q+q^2)=3*D^2-4*D+1 by grind]
    unfold D
    grind

def increment (a r : R) := 2*a*(1-a)*dropFactor r + a^2 * (dropFactor r)^2

theorem scaledPairShift {n d : R} (hn : 0 < n) (hd : 0 ≤ d) (a : R) :
    lj a (n+d) - lj a n = increment (a/n^3) (d/n) := by
  have h := divCancel d _ hn
  have hr : 0 ≤ d/n := by apply posCancel hn; rw [h]; grind
  have hp := cubePos (by grind : 0 < n+d)
  have h1 : (n+d)^3 = n^3*(1+d/n)^3 := by
    have h' := congrArg (fun x : R => (n+x)^3) h
    grind
  have h2 : a/(n+d)^3 = a/n^3 * (1-dropFactor (d/n)) := by
    apply cancelEq hp
    rw [divCancel _ _ hp,h1]
    calc
      a = (n^3*(a/n^3))*((1+d/n)^3*(1-dropFactor (d/n))) := by
        rw [divCancel _ _ (cubePos hn),dropLaw hr]; grind
      _ = _ := by grind
  rw [lj,lj,h2,increment]
  grind

theorem farIncrement {a r : R} (ha : 0 ≤ a) (ha' : 2*a ≤ 1) (hr : 0 ≤ r) :
    0 ≤ increment a r ∧ increment a r ≤ 6*a*(1-a)*r := by
  have ⟨h1,_,_,h2⟩ := dropBounds hr
  have h3 := OrderedRing.mul_nonneg ha (by grind : 0 ≤ 1-a)
  have h4 := OrderedRing.mul_nonneg h3 h1
  have h5 := OrderedRing.mul_nonneg (squareAlways a) (squareAlways (dropFactor r))
  have h6 := OrderedRing.mul_nonneg ha (by grind : 0 ≤ 1-2*a)
  have h7 := OrderedRing.mul_nonneg h6 (squareAlways (dropFactor r))
  have h8 := OrderedRing.mul_le_mul_of_nonneg_left h2 h3
  unfold increment
  grind

theorem nearIncrement {B : Bulk R} (hb : B.correct) {r : R} (hr : 0 ≤ r) :
    0 ≤ increment (alpha B) r - 6*alpha B*(1-alpha B)*r ∧
    100*(increment (alpha B) r - 6*alpha B*(1-alpha B)*r) ≤ 1091*r^2 := by
  have ⟨h1,h2,h3,_⟩ := dropBounds hr
  have h4 := Preorder.le_of_lt (alphaPositive B hb)
  have h5 := OrderedRing.mul_nonneg h4 (by have := alphaOne hb; grind : 0 ≤ alpha B-1)
  have h6 := OrderedRing.mul_le_mul_of_nonneg_left h2 h5
  have h7 := OrderedRing.mul_le_mul_of_nonneg_left h3 h5
  have h8 := OrderedRing.mul_le_mul_of_nonneg_left (squareMono h1 h2) (squareAlways (alpha B))
  have h9 := OrderedRing.mul_nonneg (squareAlways (alpha B)) (squareAlways (dropFactor r))
  have h10 := (strictRatio hb).2
  have h11 := OrderedRing.mul_nonneg (by grind : 0 ≤ 1061-1000*alpha B)
    (by grind : 0 ≤ 2100*alpha B+1028)
  have h12 : 100*(12*(alpha B*(alpha B-1))+9*(alpha B)^2) ≤ 1091 := by grind
  have h13 := OrderedRing.mul_le_mul_of_nonneg_right h12 (squareAlways r)
  unfold increment
  grind

end
end PlanarLJ.Analysis
