import LJ.Normalize

/-! A bounded, fixed-coordinate sufficient condition for Appendix B.
Only the inner instance up to radius 11 remains. The outer tail and the
passage from arbitrary configurations are proved here. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- This statement is still an open obligation. It concerns at most
1087 variable points in the closed disk of radius 11. The two fixed
points are the origin (included in Y, of weight zero) and east (excluded
from the sum). The cutoff for the sum of W is 3.1728. -/
def Packing11 (R : Type) [Field R] [LE R] [LT R] : Prop :=
  ∀ Y : Config R, Sep 1 (east::Y) → origin ∈ Y → Y.length ≤ 1088 →
    (∀ z ∈ Y, d2 origin z ≤ 121) →
    25 * vsum Y (packScore packingParameter origin east) ≤ 1983

theorem packingParameterPos : (0:R) < packingParameter := by
  have := divCancel (106091*1000^6:R) (100000*855^6:R) (by grind)
  unfold packingParameter
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem eastUnit : d2 (origin : P R) east = 1 := by
  unfold d2 origin east norm2 dot csub
  simp only
  grind

theorem farScore {B : Bulk R} (hb : B.correct) {z : P R} (hz : 121 ≤ d2 origin z) :
    alpha B * packScore packingParameter origin east z ≤ 68 * coeff B origin z := by
  have hne : (origin : P R) ≠ east := by
    intro he
    have h := congrArg Prod.fst he
    change (0:R) = 1 at h
    grind
  have hn : origin ≠ z := by
    intro he
    rw [← he] at hz
    change 121 ≤ ((0:R)-0)*(0-0)+(0-0)*(0-0) at hz
    grind
  have hs := (ratioGeometry (y := east) hn (by rw [eastUnit]; grind)).1
  have hp := alphaPositive B hb
  have h1 := coeffRadial (z := z) B hne hn
  have h2 := coeffPoly B origin east hne
  rw [eastUnit] at h2
  have h3 : alpha B * radialRatio origin east z = coeff B origin z := by
    rw [← h1,show coeff B origin east = alpha B by grind]
  have h4 := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := radialRatio origin east z))
    (by grind : 0 ≤ 25+18*angularRatio origin east z)
  have h5 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Preorder.le_of_lt hp)
    (Preorder.le_of_lt (packingParameterPos (R := R)))) h4
  have h6 := OrderedRing.mul_le_mul_of_nonneg_left hs.2 (coeffPos hb origin z)
  have h7 := congrArg (fun q => q*angularRatio origin east z) h3
  rw [packScore,if_neg hn]
  dsimp only
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem natEleven : (natR 11:R) = 11 := by rw [embedSucc,nrTen]; grind

theorem farBudget {B : Bulk R} (hb : B.correct) {X : Config R} (hx : Sep 1 X)
    (hd : ∀ z ∈ X, 121 ≤ d2 origin z) :
    50 * vsum X (packScore packingParameter origin east) ≤ 9 := by
  have h1 := tailEstimate B hb origin (by grind : (0:R) < 1) 11 (by decide) X hx
    (fun z hz => by rw [natEleven]; have := hd z hz; grind)
  rw [natEleven] at h1
  have h2 := sumCompare X (fun z => alpha B * packScore packingParameter origin east z)
      (fun z => 68*coeff B origin z) (fun z hz => farScore hb (hd z hz))
  rw [sum_mul,sum_mul] at h2
  have ha := alphaPositive B hb
  apply posCancel ha
  grind

theorem normalizedPacking {B : Bulk R} (hb : B.correct) (hp : Packing11 R)
    {Y : Config R} (hs : Sep 1 (east::Y)) (h0 : origin ∈ Y) :
    2 * vsum Y (packScore packingParameter origin east) ≤ 159 := by
  obtain ⟨U,V,h,hu,hv⟩ := partition Y (fun z => d2 origin z ≤ 121)
  have hperm : (east::Y).Perm ((east::U) ++ V) := h.cons _
  obtain ⟨su,sv,_,_⟩ := sepPart hs hperm
  have h0u : origin ∈ U := by
    rcases List.mem_append.mp (h.mem_iff.mp h0) with h'|h'
    · exact h'
    · have h1 := hv origin h'
      change ¬((0:R)-0)*(0-0)+(0-0)*(0-0) ≤ 121 at h1
      grind
  have hlen := countDisk (by grind : (0:R) < 1) su origin 11 (by decide) (by
    intro z hz
    rw [natEleven]
    rcases List.mem_cons.mp hz with rfl|hz
    · rw [eastUnit]
      grind
    · have := hu z hz
      grind)
  rw [List.length_cons] at hlen
  have h1 := hp U su h0u (by omega) hu
  have h2 := farBudget hb sv (fun z hz => by have := hv z hz; grind)
  rw [vsumPerm h,appendSum]
  grind

theorem packingFrom11 {root : R → R} (hr : RealField R root) (hp : Packing11 R) :
    PackingB R := by
  obtain ⟨B,hb⟩ := bulkExists hr
  intro s x y Y hs hsep hx he
  have hn : x ≠ y := by
    intro eq
    rw [eq] at he
    unfold d2 norm2 dot csub at he
    simp only at he
    have := OrderedRing.mul_pos hs hs
    grind
  obtain ⟨h0,h1⟩ := anchorRules hn
  have sn := anchorSeparated hn he hsep
  rw [List.map_cons,h1] at sn
  have hmem := List.mem_map.mpr (show ∃ p ∈ Y, anchor x y p = origin from ⟨x,hx,h0⟩)
  have h := normalizedPacking hb hp sn hmem
  rw [sumMap] at h
  have hh := vsumCongr Y (f := fun z => packScore packingParameter origin east (anchor x y z))
    (g := packScore packingParameter x y) (fun z _ => anchorScore hn z _)
  rw [hh] at h
  exact h

end
end PlanarLJ.Analysis
