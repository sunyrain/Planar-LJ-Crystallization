import LJ.SurfaceGain
/-! Appendix E.2, first shell. For either member of an opposite pair
the contributing projection is its absolute value. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


def cosineSquared (x s : R) := (x+s)^2 / (1+2*s*x+s^2)

def projectionWeight (x s : R) := x * cosineSquared x s

def sixWeightedDirections (x y s : R) := projectionWeight (modR x) s +
  projectionWeight (modR y) s + projectionWeight (modR (y-x)) s

theorem firstDirection {x s : R} (hx : 0 ≤ x) (hx' : x ≤ 1) (hs : 0 ≤ s) :
    0 ≤ cosineSquared x s ∧ cosineSquared x s ≤ 1 ∧
    projectionWeight x s ≤ x^3 + 2*s*(x^2-x^4)+s^2*x := by
  let d := 1+2*s*x+s^2
  have h1 := OrderedRing.mul_nonneg hs hx
  have h2 := squareAlways s
  have h3 : 1 ≤ d := by unfold d; grind
  have hd : 0 < d := by grind
  have h4 := squareMono hx hx'
  have h5 : d*cosineSquared x s = (x+s)^2 := divCancel _ _ hd
  have h6 : 0 ≤ cosineSquared x s := by
    apply posCancel hd
    rw [h5]
    have := squareAlways (x+s)
    grind
  have h7 : cosineSquared x s ≤ 1 := by
    apply posCancel hd
    rw [h5]
    unfold d at *
    grind
  refine ⟨h6,h7,?_⟩
  have hh : cosineSquared x s - x^2 ≤ 2*s*x*(1-x^2)+s^2 := by
    have h8 := OrderedRing.mul_nonneg h1 (by grind : 0 ≤ 1-x^2)
    have h9 := OrderedRing.mul_nonneg h2 (squareAlways x)
    have h10 := OrderedRing.mul_nonneg (by grind : 0 ≤ d-1)
      (by grind : 0 ≤ 2*s*x*(1-x^2)+s^2)
    apply posCancel hd
    rw [show d*(cosineSquared x s - x^2) = d*cosineSquared x s - d*x^2 by grind,h5]
    unfold d at *
    grind
  have := OrderedRing.mul_le_mul_of_nonneg_left hh hx
  rw [projectionWeight]
  grind

theorem firstWeighted {x y s : R} (h : orbitEq x y 1) (hs : 0 ≤ s) :
    20*sixWeightedDirections x y s ≤ 26+15*s+40*s^2 := by
  have h0 : (0:R) ≤ 1 := by grind
  obtain ⟨h1,h2,h3⟩ := orbitLengths h
  obtain ⟨ha,ha',_,_⟩ := absOfProjection h0 (show x*x ≤ 1*1 by grind)
  obtain ⟨hb,hb',_,_⟩ := absOfProjection h0 (show y*y ≤ 1*1 by grind)
  obtain ⟨hc,hc',_,_⟩ := absOfProjection h0 (show (y-x)*(y-x) ≤ 1*1 by grind)
  obtain ⟨e1,e2,e3,e4⟩ := firstShellMoments h
  have h4 := (firstDirection ha ha' hs).2.2
  have h5 := (firstDirection hb hb' hs).2.2
  have h6 := (firstDirection hc hc' hs).2.2
  have h7 := congrArg (fun z : R => s*z) e2
  have h8 := congrArg (fun z : R => s*z) e3
  have h9 := OrderedRing.mul_le_mul_of_nonneg_left e1 (squareAlways s)
  unfold sixWeightedDirections
  grind

def tTrial : R := 3/1000

def secondBudget (B : Bulk R) (x y s : R) :=
  (87 * sixWeightedDirections x y s)/2 + (13 * (B.z6-6))/4

theorem appendixE4b {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν)
    {p : P R} (hp : unit p) {s : R} (hs : 0 ≤ s) (ht : s ≤ tTrial) :
    secondBudget B (dot p ν) (dot (spin B.b p) ν) s < 58 := by
  have he := projectedOrbit hb.2.1 p hu
  rw [show norm2 p = 1 from hp] at he
  have h1 := firstWeighted he hs
  have h2 := (detailedZIntervals hb).2.1
  have h3 := squareMono hs ht
  have h4 := twiceHalf (87 * sixWeightedDirections (dot p ν) (dot (spin B.b p) ν) s)
  have h5 := divCancel (13*(B.z6-6)) 4 (by grind)
  have h6 : (1000:R)*tTrial=3 := divCancel _ _ (by grind)
  have h7 := congrArg (fun z : R => z^2) h6
  let w := sixWeightedDirections (dot p ν) (dot (spin B.b p) ν) s
  have heq : 4*secondBudget B (dot p ν) (dot (spin B.b p) ν) s =
      174*w + 13*(B.z6-6) := by
    unfold secondBudget w
    grind
  have hw : 20*w ≤ 26 + 15*s + 40*s^2 := h1
  have htt : 1000000 * (tTrial:R)^2 = 9 := by grind
  have ht2 : s^2 ≤ (tTrial:R)^2 := by grind
  have h8 : 1000000 * w ≤ 1302268 := by grind
  grind

theorem trialSaving {B : Bulk R} (hb : B.correct) {g q : R}
    (hg : 35144 < 100000*g) (hq : q ≤ 58) :
    61*B.b < 100000*(g*tTrial - q*tTrial^2) := by
  have h0 := hb.2.1
  have hp := hb.1
  have h1 : 1000*B.b < 867 := by
    apply Classical.byContradiction
    intro hn
    have := squareMono (by grind : (0:R) ≤ 867) (by grind : 867 ≤ 1000*B.b)
    grind
  have h2 : (1000:R)*tTrial=3 := divCancel _ _ (by grind)
  have h3 := congrArg (fun z : R => g*z) h2
  have h4 := congrArg (fun z : R => q*z^2) h2
  grind

theorem trialLower {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν) :
    ∃ g, limit (layerPartial B ν) g ∧ ∀ p, unit p → ∀ s : R, 0 ≤ s → s ≤ tTrial →
      61*B.b < 100000*(g*tTrial - secondBudget B (dot p ν) (dot (spin B.b p) ν) s*tTrial^2) := by
  obtain ⟨g,hg,_,hl⟩ := appendixE4a hr hb hu
  exact ⟨g,hg,fun _ hp _ hs ht =>
    trialSaving hb hl (Preorder.le_of_lt (appendixE4b hb hu hp hs ht))⟩

theorem finalE7Arithmetic {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {pi : R} (hpi : 314 < 100*pi) :
    1 < 500*(2*root (pi*B.b)*(61/100000)) := by
  have h0 := hb.2.1
  have hp := hb.1
  have h1 : 866 < 1000*B.b := by
    apply Classical.byContradiction
    intro hn
    have := squareMono (by grind : 0 ≤ 1000*B.b) (by grind : 1000*B.b ≤ 866)
    grind
  have ht := OrderedRing.mul_le_mul_of_nonneg_right
    (Preorder.le_of_lt hpi) (Preorder.le_of_lt hp)
  obtain ⟨hu,he⟩ := hr.2.2.1 (pi*B.b) (by grind)
  have hc := OrderedRing.mul_pos (by grind : 0 < pi) hp
  have h2 := divCancel (61:R) 100000 (by grind)
  have h3 := congrArg (fun x => x*root (pi*B.b)) h2
  apply Classical.byContradiction
  intro hn
  have := squareMono (by grind : 0 ≤ 61*root (pi*B.b))
    (by grind : 61*root (pi*B.b) ≤ 100)
  grind

end
end PlanarLJ.Analysis
