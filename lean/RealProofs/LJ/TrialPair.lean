import LJ.Changes
/-! Componentwise estimate for the displacement trial. Squared separation
n goes to n+2 t x+t² where x is the positive normal projection. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


theorem pressureFactor {a n : R} (hn : 0 < n) :
    n*radialSlope a n = 12*(a/n^3)*(1-a/n^3) := by
  have h0 := cubePos hn
  have h1 := divCancel a _ h0
  have h2 := congrArg (fun y : R => y^2) h1
  have h3 := congrArg (fun y : R => n^3*y) h1
  have h4 : 0 < n^7 := by have := OrderedRing.mul_pos (OrderedRing.mul_pos h0 h0) hn; grind
  have h5 : n^7*radialSlope a n = 12*a*(n^3-a) := divCancel _ _ h4
  apply cancelEq (OrderedRing.mul_pos h0 h0)
  grind

theorem shiftedFarPair {B : Bulk R} (hb : B.correct) {n d : R}
    (hn : 2 ≤ n) (hd : 0 ≤ d) :
    0 ≤ lj (alpha B) (n+d) - lj (alpha B) n ∧
    2*(lj (alpha B) (n+d) - lj (alpha B) n) ≤ radialSlope (alpha B) n*d := by
  have hp : 0 < n := by grind
  have hc := cubePos hp
  have h1 := cubeMono (by grind : (0:R) ≤ 2) hn
  have h2 := divCancel (alpha B) _ hc
  have h3 := (strictRatio hb).2
  have h4 : 2*(alpha B/n^3) ≤ 1 := by apply posCancel hc; grind
  have h5 := divCancel d n hp
  have h6 : 0 ≤ d/n := by apply posCancel hp; grind
  have h7 := farIncrement (Preorder.le_of_lt (ratioPositive (alphaPositive B hb) hp)) h4 h6
  have h8 := congrArg (fun z : R => z*(d/n)) (pressureFactor (a := alpha B) hp)
  have h9 := congrArg (fun z : R => z*radialSlope (alpha B) n) h5
  rw [scaledPairShift hp hd]
  grind

def firstError (x : R) := (43300*x^3 + 140*x^2 + x)/1000

theorem trialValue : (1000:R)*tTrial = 3 := divCancel _ _ (by grind)

theorem trialPos : (0:R) < tTrial := by have := trialValue (R := R); grind

theorem firstErrorBounds {x : R} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ firstError x ∧ firstError x ≤ 44 := by
  have h1 := squareMono hx hx'
  have h2 := cubeMono hx hx'
  have h3 := cubeMono (by grind : (0:R) ≤ 0) hx
  have h4 := squareAlways x
  have he : 1000*firstError x = 43300*x^3 + 140*x^2 + x := divCancel _ _ (by grind)
  grind

theorem firstErrorMajorant {x : R} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    -38*x+1091*x*(2*x+tTrial)^2 ≤ 100*firstError x := by
  have h1 := squareMono hx hx'
  have h2 := OrderedRing.mul_nonneg hx (by grind : 0 ≤ 1-x^2)
  have h3 := squareAlways x
  have h4 := cubeMono (by grind : (0:R) ≤ 0) hx
  have h5 := trialValue (R := R)
  have h6 := congrArg (fun z : R => x*z^2) h5
  have h7 := congrArg (fun z : R => x^2*z) h5
  have he : 1000*firstError x = 43300*x^3 + 140*x^2 + x := divCancel _ _ (by grind)
  grind

theorem shiftedNearPair {B : Bulk R} (hb : B.correct) {x : R} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let t := (tTrial:R)
    let d := 2*t*x+t^2
    let diff := lj (alpha B) (1+d) - lj (alpha B) 1
    t*(radialSlope (alpha B) 1*x^2) - t^2 ≤ x*diff ∧
    x*diff ≤ t*(radialSlope (alpha B) 1*x^2) + t^2*firstError x := by
  let t := (tTrial:R)
  let d := 2*t*x+t^2
  have ht : 0 < t := trialPos
  have ht' := squareAlways t
  have hd : 0 ≤ d := by
    have := OrderedRing.mul_nonneg (Preorder.le_of_lt ht) hx
    unfold d; grind
  have h1 := scaledPairShift (by grind : (0:R) < 1) hd (alpha B)
  rw [show alpha B/(1:R)^3 = alpha B by grind,show d/(1:R)=d by grind] at h1
  have h2 := pressureFactor (a := alpha B) (by grind : (0:R) < 1)
  rw [show alpha B/(1:R)^3 = alpha B by grind] at h2
  have h3 := nearIncrement hb hd
  have hw : 0 ≤ 2*(lj (alpha B) (1+d) - lj (alpha B) 1) - radialSlope (alpha B) 1*d ∧
      100*(lj (alpha B) (1+d) - lj (alpha B) 1) ≤ 50*radialSlope (alpha B) 1*d + 1091*d^2 := by
    have := congrArg (fun z : R => z*d) h2
    constructor <;> grind
  have h4 := OrderedRing.mul_nonneg hx hw.1
  have h5 := OrderedRing.mul_le_mul_of_nonneg_left hw.2 hx
  have h6 := OrderedRing.mul_le_mul_of_nonneg_right (firstErrorMajorant hx hx') ht'
  have ⟨h7,h8⟩ := unitSlope hb
  have h9 := OrderedRing.mul_le_mul_of_nonneg_right h7 (OrderedRing.mul_nonneg hx ht')
  have h10 := OrderedRing.mul_le_mul_of_nonneg_right h8 (OrderedRing.mul_nonneg hx ht')
  have h11 := OrderedRing.mul_le_mul_of_nonneg_right hx' ht'
  change t*(radialSlope (alpha B) 1*x^2) - t^2 ≤ x*(lj (alpha B) (1+d) - lj (alpha B) 1) ∧
    x*(lj (alpha B) (1+d) - lj (alpha B) 1) ≤ t*(radialSlope (alpha B) 1*x^2) + t^2*firstError x
  unfold d t at *
  constructor <;> grind

end
end PlanarLJ.Analysis
