import LJ.Edits

/-! Translate, rotate and rescale a fixed contact. No angle choices
or trigonometric operations are used in this change of coordinates. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def anchor (x y z : P R) : P R :=
  (dot (csub z x) (csub y x)/d2 x y, cross (csub y x) (csub z x)/d2 x y)

def east : P R := (1,0)

theorem anchorRules {x y : P R} (h : x ≠ y) :
    anchor x y x = origin ∧ anchor x y y = east := by
  have hd := squarePos x y h
  have h0 : (0:R)/d2 x y = 0 := by apply cancelEq hd; rw [divCancel _ _ hd]; grind
  have h1 : d2 x y/d2 x y = 1 := by apply cancelEq hd; rw [divCancel _ _ hd]; grind
  have h2 : dot (csub x x) (csub y x) = 0 := by unfold dot csub; simp only; grind
  have h3 : cross (csub y x) (csub x x) = 0 := by unfold cross csub; simp only; grind
  have h4 : dot (csub y x) (csub y x) = d2 x y := distSymm _ _
  have h5 : cross (csub y x) (csub y x) = 0 := by unfold cross; grind
  simp only [anchor,h2,h3,h4,h5,h0,h1,origin,east,and_self]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem frameMetric (x y a b : P R) :
    (dot (csub a x) (csub y x)-dot (csub b x) (csub y x))^2 +
    (cross (csub y x) (csub a x)-cross (csub y x) (csub b x))^2 =
    d2 x y * d2 a b := by
  unfold d2 norm2 dot csub cross
  simp only
  grind

theorem anchorMetric {x y : P R} (h : x ≠ y) (a b : P R) :
    d2 x y * d2 (anchor x y a) (anchor x y b) = d2 a b := by
  have hd := squarePos x y h
  have h1 (z : P R) : d2 x y*(anchor x y z).1 = dot (csub z x) (csub y x) :=
    divCancel _ _ hd
  have h2 (z : P R) : d2 x y*(anchor x y z).2 = cross (csub y x) (csub z x) :=
    divCancel _ _ hd
  have hh := frameMetric x y a b
  rw [← h1 a,← h1 b,← h2 a,← h2 b] at hh
  apply cancelEq hd
  change d2 x y * (d2 x y * (((anchor x y a).1-(anchor x y b).1) *
    ((anchor x y a).1-(anchor x y b).1) + ((anchor x y a).2-(anchor x y b).2) *
    ((anchor x y a).2-(anchor x y b).2))) = _
  grind

theorem anchorInjective {x y : P R} (h : x ≠ y) :
    Function.Injective (anchor x y) := by
  intro a b he
  apply Classical.byContradiction
  intro hn
  have hp := squarePos a b hn
  have hm := anchorMetric h a b
  rw [he] at hm
  have hh (z : P R) : d2 z z = 0 := by unfold d2 norm2 dot csub; simp only; grind
  rw [hh] at hm
  grind

theorem anchorSeparated {x y : P R} {s : R} {X : Config R} (hn : x ≠ y)
    (he : d2 x y = s*s) (hp : Sep s X) : Sep 1 (X.map (anchor x y)) := by
  refine ⟨hp.1.map (anchor x y) (fun _ _ h e => h (anchorInjective hn e)),?_⟩
  intro a ha b hb hab
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
  have h := hp.2 p hp' q hq (fun he => hab (congrArg _ he))
  apply posCancel (squarePos x y hn)
  rw [anchorMetric hn]
  grind

theorem anchorScore {x y : P R} (h : x ≠ y) (z : P R) (a : R) :
    packScore a origin east (anchor x y z) = packScore a x y z := by
  have ⟨h0,h1⟩ := anchorRules h
  by_cases hn : x = z
  · subst z
    simp [packScore,h0]
  have hz : origin ≠ anchor x y z := fun he => hn (anchorInjective h (h0.trans he))
  have hd := squarePos x z hn
  have ht := squarePos _ _ hz
  have hh := anchorMetric h x z
  rw [h0] at hh
  have hd1 : d2 (origin : P R) east = 1 := by
    unfold d2 origin east norm2 dot csub
    simp only
    grind
  have hd2 : dot (csub (anchor x y z) origin) (csub east origin) = (anchor x y z).1 := by
    unfold dot origin east csub
    simp only
    grind
  have hh1 : angularRatio origin east (anchor x y z) = angularRatio x y z := by
    unfold angularRatio
    rw [hd2]
    have h2 : d2 x y*(anchor x y z).1 = dot (csub z x) (csub y x) :=
      divCancel _ _ (squarePos x y h)
    apply cancelEq hd
    rw [divCancel _ _ hd,← hh]
    have h3 := congrArg (fun u => d2 x y*u) (divCancel (anchor x y z).1 _ ht)
    grind
  have hh2 : radialRatio origin east (anchor x y z) = radialRatio x y z := by
    unfold radialRatio
    rw [hd1]
    congr 1
    apply cancelEq hd
    rw [divCancel _ _ hd,← hh]
    have h3 := congrArg (fun u => d2 x y*u) (divCancel 1 _ ht)
    grind
  rw [packScore,if_neg hz,packScore,if_neg hn,hh1,hh2]

end
end PlanarLJ.Analysis
