import LJ.Moment
/-! Direct telescoping bound for the absolute first moment on coefficient
shells. This avoids the disk integral estimate on page 21. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


theorem fifthWeight {t r w : R} (ht : 0 < t) (hr : 0 < r) (ht' : t*t ≤ 2*(r*r))
    (hw : 0 ≤ w) (hv : 1000*(r*r)^3*w ≤ 2122) : t^5*(r*w) ≤ 13 := by
  have h1 := squareMono (OrderedRing.mul_nonneg (Preorder.le_of_lt ht)
    (Preorder.le_of_lt ht)) ht'
  have h2 := squareAlways (3*r-2*t)
  have h3 := squareAlways r
  have h4 : 2*t ≤ 3*r := rootCompare (by grind) (by grind)
  have h5 := OrderedRing.mul_le_mul_of_nonneg_left h4 (Preorder.le_of_lt (fourthPos ht))
  have h6 := OrderedRing.mul_le_mul_of_nonneg_right h1 (Preorder.le_of_lt hr)
  have h7 : t^5 ≤ 6*r^5 := by grind
  have h8 := OrderedRing.mul_le_mul_of_nonneg_right h7
    (OrderedRing.mul_nonneg (Preorder.le_of_lt hr) hw)
  grind

theorem momentTailTerm {B : Bulk R} {root : R → R} (hr : RealField R root) (hb : B.correct)
    {k : Nat} (hk : 22 ≤ k) (p : P R) (hp : p ∈ shell B.b k) :
    (natR (k+1))^5*radialMoment B root p ≤ 13 := by
  have h := shellLower hb.2.1 k p hp
  have ht := natOrder (R := R) hk
  rw [nr22] at ht
  have hp' := natPos (R := R) (by omega : 0 < k+1)
  have h1 := squareMono (by grind : (0:R) ≤ 23)
    (by rw [embedSucc]; grind : 23 ≤ (natR (k+1):R))
  have hv := (frozenWeightBounds hb (by grind : 1 ≤ norm2 p)).2
  have h2 := (hr.2.2.1 _ (by grind : 0 ≤ norm2 p)).2
  apply fifthWeight hp' (rootPos hr (by grind : 0 < norm2 p)) (by rw [h2]; exact h)
  · exact (Compact.absBounds _).2.2
  · rw [h2]
    exact hv

theorem thirdTelescope {t a : R} (ht : 0 < t) (h : (t+1)^5 * a ≤ 13*(8*(t+1))) :
    a + 35/(t+1)^3 ≤ 35/t^3 := by
  have hp : 0 < t+1 := by grind
  have h1 : (t+1)^4 * a ≤ 104 := by apply posCancel hp; grind
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left h1 (Preorder.le_of_lt (cubePos ht))
  have h3 := OrderedRing.mul_pos ht ht
  have h4 := cubePos ht
  have h5 := congrArg (fun u => (t+1)^4*u) (divCancel 35 _ (cubePos ht))
  have h6 := congrArg (fun u => (t+1)*t^3*u) (divCancel 35 _ (cubePos hp))
  apply posCancel (OrderedRing.mul_pos (cubePos ht) (fourthPos hp))
  grind

theorem momentPartial {B : Bulk R} {root : R → R} (hr : RealField R root) (hb : B.correct)
    {n : Nat} (hn : 22 ≤ n) :
    boxSum B.b (radialMoment B root) n + 35/(natR n)^3 ≤
    boxSum B.b (radialMoment B root) 22 + 35/22^3 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hh : 22 ≤ k
    · have h := ih hh
      have hu := sumUpperScaled (shell B.b k) (radialMoment B root) (natR (k+1)^5)
        13 (momentTailTerm hr hb hh)
      rw [shellLength,embedEight,embedSucc] at hu
      have ha := thirdTelescope (natPos (by omega : 0 < k)) hu
      have he : boxSum B.b (radialMoment B root) (k+1) =
          vsum (shell B.b k) (radialMoment B root) + boxSum B.b (radialMoment B root) k := by
        unfold boxSum
        rw [latticeBox,appendSum]
      rw [he,embedSucc]
      grind
    · have he : k+1 = 22 := by omega
      rw [he,nr22]
      exact le_refl _

theorem momentCap {B : Bulk R} {root : R → R} (hr : RealField R root) (hb : B.correct)
    {k : Nat} (hk : 22 ≤ k) :
    100*boxSum B.b (radialMoment B root) k < 762 := by
  have h1 := smallerMomentBox hr hb
  have h2 := momentPartial hr hb hk
  have h3 := divCancel 35 ((22:R)^3) (by grind)
  have h4 := positiveRatio (by grind : (0:R) < 35) (cubePos (natPos (by omega : 0 < k)))
  grind

end
end PlanarLJ.Analysis
