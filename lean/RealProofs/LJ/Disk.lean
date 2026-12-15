import LJ.Cell20
/-! Pointwise inner/outer radius comparison for (19), with no maximizer
or regularity of the support function required. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


theorem orbitCap {r x y n : R} (h : orbitEq x y n)
    (hx : -r ≤ x ∧ x ≤ r) (hy : -r ≤ y ∧ y ≤ r) (hz : -r ≤ y-x ∧ y-x ≤ r) :
    3*n ≤ 4*r^2 := by
  have h1 := OrderedRing.mul_nonneg (by grind : 0 ≤ r-x) (by grind : 0 ≤ r+x)
  have h2 := OrderedRing.mul_nonneg (by grind : 0 ≤ r-y) (by grind : 0 ≤ r+y)
  have h3 := OrderedRing.mul_nonneg (by grind : 0 ≤ r-(y-x)) (by grind : 0 ≤ r+(y-x))
  unfold orbitEq at h
  by_cases h4 : 0 ≤ x
  · by_cases h5 : 0 ≤ y
    · by_cases h6 : x ≤ y
      · have := OrderedRing.mul_nonneg h4 (by grind : 0 ≤ y-x); grind
      · have := OrderedRing.mul_nonneg h5 (by grind : 0 ≤ x-y); grind
    · have := OrderedRing.mul_nonneg h4 (by grind : 0 ≤ -y); grind
  · by_cases h5 : 0 ≤ y
    · have := OrderedRing.mul_nonneg h5 (by grind : 0 ≤ -x); grind
    · by_cases h6 : x ≤ y
      · have := OrderedRing.mul_nonneg (by grind : 0 ≤ -y) (by grind : 0 ≤ y-x); grind
      · have := OrderedRing.mul_nonneg (by grind : 0 ≤ -x) (by grind : 0 ≤ x-y); grind

theorem oppositeConstraints {B : Bulk R} {root : R → R} (hr : RealField R root)
    (hb : B.correct) {c : P R → R} (hc : CellLaw B root c)
    {x ν : P R} (hx : wulff c x) (hu : unit ν) : -c ν ≤ dot x ν ∧ dot x ν ≤ c ν := by
  have h := hx (opp ν) ((oppNorm ν).trans hu)
  have he : dot x (opp ν) = -dot x ν := by simp only [dot,opp]; grind
  rw [he,(tensionSymmetry hr hb hc hu).2] at h
  exact ⟨by grind,hx _ hu⟩

theorem sixfoldInradius {B : Bulk R} {root : R → R} (hr : RealField R root)
    (hb : B.correct) {c : P R → R} (hc : CellLaw B root c)
    {x ν : P R} (hx : wulff c x) (hu : unit ν) : B.b*root (norm2 x) ≤ c ν := by
  have h1 := oppositeConstraints hr hb hc hx hu
  have hx' := (spinBody hr hb hc _).mpr hx
  have h2 := oppositeConstraints hr hb hc hx' hu
  have h3 := oppositeConstraints hr hb hc ((spinBody hr hb hc _).mpr hx') hu
  have he : dot (spin B.b (spin B.b x)) ν = dot (spin B.b x) ν-dot x ν := by
    rw [spinSecond hb.2.1]; simp only [dot,csub]; grind
  rw [he] at h3
  have h4 := orbitCap (projectedOrbit hb.2.1 x hu) h1 h2 h3
  have h5 := (hr.2.2.1 _ (normNonnegative x)).2
  have h6 := congrArg (fun z => z*norm2 x) hb.2.1
  have h7 := congrArg (fun z => B.b*B.b*z) h5
  apply rootCompare (by grind)
  grind

theorem inradiusDisk {B : Bulk R} {root : R → R} (hr : RealField R root)
    (hb : B.correct) {c : P R → R} (hc : CellLaw B root c)
    {x y : P R} (hx : wulff c x) (hy : 4*norm2 y ≤ 3*norm2 x) : wulff c y := by
  intro ν hu
  apply le_trans _ (sixfoldInradius hr hb hc hx hu)
  have h := (orbitLengths (projectedOrbit hb.2.1 y hu)).1
  obtain ⟨h0,h1⟩ := hr.2.2.1 _ (normNonnegative x)
  have h2 := congrArg (fun z => z*norm2 x) hb.2.1
  have h3 := congrArg (fun z => B.b*B.b*z) h1
  apply rootCompare (OrderedRing.mul_nonneg (Preorder.le_of_lt hb.1) h0)
  grind

end
end PlanarLJ.Analysis
