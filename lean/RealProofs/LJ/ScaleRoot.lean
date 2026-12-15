import LJ.Reduction
/-! Existence of the optimal scale.
The proof uses only the order completeness and square-root clauses of RealField. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


theorem positiveRatio {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < x/y := by
  have he := divCancel x y hy
  apply Classical.byContradiction; intro h
  have := OrderedRing.mul_nonneg (by grind : 0 ≤ y) (by grind : 0 ≤ -(x/y))
  grind

theorem cubeStepBound {v w m : R} (hv : 0 ≤ v) (hw : v ≤ w) (hm : w ≤ m) :
    w^3 - v^3 ≤ (w-v)*(3*m*m) := by
  have h1 := squareMono hv (show v ≤ m by grind)
  have h2 := squareMono (by grind : 0 ≤ w) hm
  have h3 := OrderedRing.mul_nonneg (by grind : 0 ≤ w) (by grind : 0 ≤ w-v)
  have := OrderedRing.mul_nonneg (by grind : 0 ≤ w-v)
    (by grind : 0 ≤ 3*m*m - (w*w+w*v+v*v))
  grind

theorem smallStep {z c : R} (hz : 0 < z) (hc : 0 ≤ c) :
    ∃ t : R, 0 < t ∧ t < 1 ∧ t*c < z := by
  have h : 0 < z+c+1 := by grind
  let t := z/(z+c+1)
  have ht : 0 < t := positiveRatio hz h
  have he : (z+c+1)*t=z := divCancel z _ h
  have hz' := OrderedRing.mul_pos hz ht
  refine ⟨t,ht,?_,by grind⟩
  apply Classical.byContradiction; intro ha
  have := OrderedRing.mul_nonneg (by grind : 0 ≤ z+c+1) (by grind : 0 ≤ t-1)
  grind

theorem positiveCubeRoot {root : R → R} (hr : RealField R root) {a : R} (ha : 0 < a) :
    ∃ u, 0 < u ∧ u^3 = a := by
  let S := fun x : R => 0 ≤ x ∧ x^3 ≤ a
  have hz : S 0 := by unfold S; grind
  have hbd : ∀ x, S x → x ≤ a+1 := by
    intro x hx
    change 0 ≤ x ∧ x^3 ≤ a at hx
    apply Classical.byContradiction; intro hn
    have h1 := squareMono (by grind : (0:R) ≤ 1) (show 1 ≤ x by grind)
    have := OrderedRing.mul_nonneg hx.1 (by grind : 0 ≤ x*x-1)
    grind
  obtain ⟨u,hub,hmin⟩ := hr.1 S ⟨0,hz⟩ ⟨a+1,hbd⟩
  have hu := hub 0 hz
  have hc : 0 ≤ 3*(u+1)*(u+1) := by
    have := OrderedRing.mul_nonneg (by grind : 0 ≤ u+1) (by grind : 0 ≤ u+1)
    grind
  have h₁ : a ≤ u^3 := by
    apply Classical.byContradiction; intro hn
    obtain ⟨t,ht,hs,hg⟩ := smallStep (by grind : 0 < a-u^3) hc
    have hb := cubeStepBound hu (show u ≤ u+t by grind) (show u+t ≤ u+1 by grind)
    have h := hub (u+t) ⟨by grind,by grind⟩
    grind
  have h₂ : u^3 ≤ a := by
    apply Classical.byContradiction; intro hn
    obtain ⟨t,ht,_,hg⟩ := smallStep (by grind : 0 < u^3-a) hc
    have h := hmin (u-t) (by
      intro x hx
      change 0 ≤ x ∧ x^3 ≤ a at hx
      have hxu := hub x hx
      have hb := cubeStepBound hx.1 hxu (show u ≤ u+1 by grind)
      apply Classical.byContradiction; intro hh
      have := OrderedRing.mul_nonneg (by grind : 0 ≤ t-(u-x)) hc
      grind)
    grind
  have he : u^3 = a := by grind
  have hn : u ≠ 0 := by intro h; rw [h] at he; grind
  exact ⟨u,by grind, he⟩

theorem positiveSixthRoot {root : R → R} (hr : RealField R root) {a : R} (ha : 0 < a) :
    ∃ s, 0 < s ∧ s^6 = a := by
  obtain ⟨u,hu,he⟩ := positiveCubeRoot hr ha
  have h := (hr.2.2.1 u (by grind)).2
  exact ⟨root u,rootPos hr hu,by
    have h' := congrArg (fun x : R => x^3) h
    grind⟩

end
end PlanarLJ.Analysis
