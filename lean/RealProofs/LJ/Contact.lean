import LJ.Forces

/-! The remaining finite geometric bound from Appendix B, stated without
minimizers, equilibrium, lattice sums or a Lennard-Jones parameter. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def packingParameter : R := (106091*1000^6:R)/(100000*855^6)
def angularRatio (x y z : P R) : R := dot (csub z x) (csub y x)/d2 x z
def radialRatio (x y z : P R) : R := (d2 x y / d2 x z)^3

/-- Twenty-five times the score W in Appendix B. The origin is omitted.
Here r = |z-x|/|y-x| and the two ratios are r^(-6) and cos(theta)/r. -/
def packScore (a : R) (x y z : P R) : R :=
  if x = z then 0 else
    let w := radialRatio x y z
    let q := angularRatio x y z
    w * (50+18*q) - a * w^2 * (25+18*q)

/-- The fixed contact is y. This is a pending packing inequality, at
the exact threshold 159/50. It is independent of the energy minimization. -/
def PackingB (R : Type) [Field R] [LE R] [LT R] : Prop :=
  ∀ (s : R) (x y : P R) (Y : Config R), 0 < s →
    Sep s (y::Y) → x ∈ Y → d2 x y = s*s →
    2*vsum Y (packScore packingParameter x y) ≤ 159

theorem packParameterBound : (packingParameter:R) < 3 := by
  have := divCancel (106091*1000^6:R) (100000*855^6:R) (by grind)
  unfold packingParameter
  grind

theorem hardContact {B : Bulk R} (hb : B.correct) {x y : P R} (hn : x ≠ y)
    (h : (100:R)^2*d2 x y ≤ 82^2) : 345 < 100*coeff B x y := by
  have hd := squarePos x y hn
  have ht := cubeMono (by grind : 0 ≤ 100^2*d2 x y) h
  have ha := alphaFloor hb
  have hp := coeffPos hb x y
  have he := coeffPoly B x y hn
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right ht hp
  grind

theorem angularLower {x y z : P R} (hn : x ≠ z)
    (hd : d2 x y ≤ d2 x z) : -1 ≤ angularRatio x y z := by
  have hh : 0 ≤ d2 x y + d2 x z + 2*dot (csub z x) (csub y x) := by
    have := OrderedRing.sq_nonneg (a := (z.1-x.1)+(y.1-x.1))
    have := OrderedRing.sq_nonneg (a := (z.2-x.2)+(y.2-x.2))
    unfold d2 norm2 dot csub
    simp only
    grind
  unfold angularRatio
  apply posCancel (squarePos x z hn)
  rw [divCancel _ _ (squarePos x z hn)]
  grind

theorem scoreDecreases {x y z : P R} {a b : R} (hd : d2 x y ≤ d2 x z)
    (ha : a ≤ b) : packScore b x y z ≤ packScore a x y z := by
  by_cases hn : x = z
  · rw [packScore,packScore,if_pos hn,if_pos hn]; exact le_refl _
  have h1 := angularLower hn hd
  have h2 := OrderedRing.sq_nonneg (a := radialRatio x y z)
  have h3 := OrderedRing.mul_nonneg h2 (by grind : 0 ≤ 25+18*angularRatio x y z)
  have h4 := OrderedRing.mul_le_mul_of_nonneg_right ha h3
  rw [packScore,packScore,if_neg hn,if_neg hn]
  dsimp only
  grind

theorem coeffRadial (B : Bulk R) {x y z : P R} (hy : x ≠ y) (hz : x ≠ z) :
    coeff B x y * radialRatio x y z = coeff B x z := by
  have h1 := coeffPoly B x y hy
  have h2 := coeffPoly B x z hz
  have h3 := congrArg (fun t => t^3) (divCancel (d2 x y) _ (squarePos x z hz))
  have h4 := congrArg (fun t => coeff B x y*t) h3
  apply cancelEq (cubePos (squarePos x z hz))
  unfold radialRatio
  grind

theorem packIdentity (B : Bulk R) {x y : P R} (hy : x ≠ y) (z : P R) :
    coeff B x y * packScore (coeff B x y) x y z =
      -25*pair B x z + 3*forceTerm B x (csub y x) z/2 := by
  by_cases hz : x = z
  · subst z
    simp only [packScore,pair,forceTerm,coeff]
    rw [Field.div_eq_mul_inv]
    grind
  have h := coeffRadial B hy hz
  have h1 := congrArg (fun t => t^2) h
  have h2 := congrArg (fun t => t*angularRatio x y z) h
  have h3 := congrArg (fun t => t*angularRatio x y z) h1
  rw [packScore,if_neg hz,pairCoeff]
  have hh := twiceHalf (3*forceTerm B x (csub y x) z)
  change _ = -25*((coeff B x z)^2-2*coeff B x z) +
    3*forceTerm B x (csub y x) z/2
  have hf : forceTerm B x (csub y x) z =
      12*coeff B x z*(1-coeff B x z)*angularRatio x y z := rfl
  dsimp only
  grind

theorem sumScore (B : Bulk R) {x y : P R} (hy : x ≠ y) (X : Config R) :
    2*coeff B x y * vsum X (packScore (coeff B x y) x y) =
      -50*vsum X (pair B x) + 3*vsum X (forceTerm B x (csub y x)) := by
  rw [← sum_mul,← sum_mul,← sum_mul,← sum_add]
  apply vsumCongr
  intro z _
  have := packIdentity B hy z
  have := twiceHalf (3*forceTerm B x (csub y x) z)
  grind

theorem fixedContact {x y : P R} (h : x ≠ y) (a : R) :
    packScore a x y y = 68-43*a := by
  have hp := squarePos x y h
  have hh : d2 x y/d2 x y = 1 := by apply cancelEq hp; rw [divCancel _ _ hp]; grind
  have h1 : angularRatio x y y = 1 := by
    change d2 y x / d2 x y = 1
    rw [distSymm,hh]
  have h2 : radialRatio x y y = 1 := by rw [radialRatio,hh]; grind
  rw [packScore,if_neg h]
  dsimp only
  rw [h1,h2]
  grind

theorem contactExclusion (hpack : PackingB R) {B : Bulk R} (hb : B.correct)
    {s : R} (hs : 0 < s) {X : Config R} (hx : Sep s X)
    {x y : P R} (hxx : x ∈ X) (hyy : y ∈ X) (hne : x ≠ y) (he : d2 x y = s*s)
    (hu : vsum X (pair B x) ≤ 0) (hf : vsum X (forceTerm B x (csub y x)) = 0) :
    82^2 < (100:R)^2 * d2 x y := by
  apply Classical.byContradiction
  intro hn
  have ha := hardContact hb hne (by grind : (100:R)^2*d2 x y ≤ 82^2)
  have hp : 0 < coeff B x y := by grind
  have h0 := sumScore B hne X
  have h1 : 0 ≤ vsum X (packScore (coeff B x y) x y) := by
    apply posCancel hp
    grind
  obtain ⟨Y,hp'⟩ := permSite hyy
  have h2 : Sep s (y::Y) := by
    exact ⟨hp'.nodup hx.1,fun a h b h' =>
      hx.2 a (hp'.mem_iff.mpr h) b (hp'.mem_iff.mpr h')⟩
  have h3 := (List.mem_cons.mp (hp'.mem_iff.mp hxx)).resolve_left hne
  have h4 := hpack s x y Y hs h2 h3 he
  have h5 : vsum Y (packScore (coeff B x y) x y) ≤ vsum Y (packScore packingParameter x y) := by
    apply sumCompare
    intro z hz
    by_cases hh : x = z
    · simp only [packScore,if_pos hh]; exact le_refl _
    have hd := h2.2 x (List.mem_cons_of_mem _ h3) z (List.mem_cons_of_mem _ hz) hh
    have := packParameterBound (R := R)
    exact scoreDecreases (by grind) (by grind)
  rw [vsumPerm hp'] at h1
  change 0 ≤ packScore (coeff B x y) x y y + vsum Y (packScore (coeff B x y) x y) at h1
  rw [fixedContact hne] at h1
  grind

theorem separation82 {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    (hpack : PackingB R) {n : Nat} {m : R} (hm : minimum B n m)
    {X : Config R} (hx : admissible n X) (he : energy B X = m)
    (x : P R) (hxx : x ∈ X) (y : P R) (hyy : y ∈ X) (hne : x ≠ y) :
    82^2 < (100:R)^2 * d2 x y := by
  obtain ⟨s,hs,hsep,a,ha,b,hb',hab,he'⟩ := closest hr hx.1 hxx hyy hne
  have h := contactExclusion hpack hb hs hsep ha hb' hab he'
    (siteNonpos B hb hm hx he a ha) (forceBalance hm hx he ha _)
  have hd := hsep.2 x hxx y hyy hne
  grind

end
end PlanarLJ.Analysis
