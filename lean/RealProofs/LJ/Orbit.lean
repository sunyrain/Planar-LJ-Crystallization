import LJ.Recovery
import LJ.DilationDigits
/-! Appendix E.2. Three representatives of opposite pairs in a sixfold
orbit. These estimates include arbitrary real unit normals, including
zero projections. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


def orbitEq (x y n : R) := 4*(x*x-x*y+y*y) = 3*n

theorem projectedOrbit {b : R} (hb : 4*b*b = 3) (p : P R) {ν : P R} (hu : unit ν) :
    orbitEq (dot p ν) (dot (spin b p) ν) (norm2 p) := by
  have h₁ : 2*dot (spin b p) ν = dot p ν + 2*b*cross p ν := by
    simp only [dot,cross,spin]
    grind
  have h₂ : (dot p ν)^2 + (cross p ν)^2 = norm2 p := by
    have h := congrArg (fun z : R => z*norm2 p) (show norm2 ν = 1 from hu)
    simp only [norm2,dot,cross] at *
    grind
  have h₃ := congrArg (fun z : R => z*(cross p ν)^2) hb
  have h₄ := congrArg (fun z : R => (z-dot p ν)^2) h₁
  unfold orbitEq
  grind

theorem orbitSquares {x y n : R} (h : orbitEq x y n) :
    2*(x^2+y^2+(y-x)^2) = 3*n ∧ 8*(x^4+y^4+(y-x)^4) = 9*n^2 := by
  unfold orbitEq at h
  have := congrArg (fun z : R => z^2) h
  constructor <;> grind

theorem orbitLengths {x y n : R} (h : orbitEq x y n) :
    x*x ≤ n ∧ y*y ≤ n ∧ (y-x)*(y-x) ≤ n := by
  unfold orbitEq at h
  have := squareAlways (2*y-x)
  have := squareAlways (2*x-y)
  have := squareAlways (x+y)
  grind

theorem absOfProjection {x r : R} (hr : 0 ≤ r) (hx : x*x ≤ r*r) :
    0 ≤ modR x ∧ modR x ≤ r ∧ (modR x)^2 = x^2 ∧ (modR x)^4 = x^4 := by
  have h₁ := rootCompare hr hx
  have h₂ := rootCompare hr (show -x*(-x) ≤ r*r by grind)
  unfold modR
  split <;> grind

theorem orbitAbs {x y n r : R} (h : orbitEq x y n)
    (hr : 0 ≤ r) (hn : n ≤ r*r) :
    modR x+modR y+modR (y-x) ≤ 2*r := by
  obtain ⟨h1,h2,h3⟩ := orbitLengths h
  obtain ⟨_,ha,_,_⟩ := absOfProjection hr (le_trans h1 hn)
  obtain ⟨_,hb,_,_⟩ := absOfProjection hr (le_trans h2 hn)
  obtain ⟨_,hc,_,_⟩ := absOfProjection hr (le_trans h3 hn)
  unfold modR at ha hb hc ⊢
  by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> by_cases hd : y-x < 0 <;>
    simp only [hx,hy,hd,if_true,if_false] at ha hb hc ⊢ <;> grind

def lostProjection (x : R) := if 1 < x then x*(x-1) else 0

theorem lostLower (x : R) :
    x^2-modR x ≤ lostProjection x + lostProjection (-x) := by
  have h : ∀ y : R, 0 ≤ y → y ≤ 1 → y*y ≤ y := fun y h1 h2 => by
    have := OrderedRing.mul_nonneg h1 (by grind : 0 ≤ 1-y)
    grind
  by_cases hx : x < 0
  · rw [modR,if_pos hx,lostProjection,if_neg (by grind),lostProjection]
    split
    · grind
    · have := h (-x) (by grind) (by grind); grind
  · rw [modR,if_neg hx,lostProjection,lostProjection,if_neg (show ¬1 < -x by grind)]
    split
    · grind
    · have := h x (by grind) (by grind); grind

def lostSix (x y : R) := lostProjection x + lostProjection (-x) +
  (lostProjection y + lostProjection (-y)) +
  (lostProjection (y-x) + lostProjection (-(y-x)))

theorem sixProjectionGain {x y n r : R} (h : orbitEq x y n)
    (hr : 0 ≤ r) (hn : n ≤ r*r) :
    3*n - 4*r ≤ 2*lostSix x y := by
  have h1 := (orbitSquares h).1
  have h2 := orbitAbs h hr hn
  have h3 := lostLower x
  have h4 := lostLower y
  have h5 := lostLower (y-x)
  unfold lostSix
  grind

theorem cubeMajorant (a : R) : 390*a^3 ≤ 169*a^2+225*a^4 := by
  have := squareAlways (a*(15*a-13))
  grind

theorem firstShellMoments {x y : R} (h : orbitEq x y 1) :
    modR x+modR y+modR (y-x) ≤ 2 ∧
    2*((modR x)^2+(modR y)^2+(modR (y-x))^2) = 3 ∧
    8*((modR x)^4+(modR y)^4+(modR (y-x))^4) = 9 ∧
    10*((modR x)^3+(modR y)^3+(modR (y-x))^3) ≤ 13 := by
  obtain ⟨h1,h2,h3⟩ := orbitLengths h
  have ht : (0:R) ≤ 1 := by grind
  have ha := absOfProjection ht (show x*x ≤ 1*1 by grind)
  have hb := absOfProjection ht (show y*y ≤ 1*1 by grind)
  have hc := absOfProjection ht (show (y-x)*(y-x) ≤ 1*1 by grind)
  have hl := orbitAbs h ht (by grind)
  have he := orbitSquares h
  have h4 := cubeMajorant (modR x)
  have h5 := cubeMajorant (modR y)
  have h6 := cubeMajorant (modR (y-x))
  grind

end
end PlanarLJ.Analysis
