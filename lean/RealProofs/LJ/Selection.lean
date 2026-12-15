import Std

/-!
The final algebra in sections 8.2–8.3, over any linearly ordered
commutative ring. Clearing positive denominators avoids rounding and division.
B is 2 √(A |Ω|), e is the limiting excess, and T is the interior variation.
The two analytic bounds and the competitor bound remain explicit hypotheses.
-/
namespace PlanarLJ.Selection
open Std Lean.Grind
variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- If M is at most 1453487/10⁶ + 33952/2840913, then M<22/15. -/
theorem radius {M : R}
    (h : (1000000 * 2840913) * M ≤ 1453487 * 2840913 + 33952 * 1000000) :
    15 * M < 22 := by grind

theorem margin {e P T M B : R} (hm : 15 * M < 22) (ht : 0 ≤ T)
    (micro : 6 * P + T ≤ 6 * e) (geometry : 10 * B ≤ 10 * P + M * T) :
    50 * B + T ≤ 50 * e := by
  have h := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt hm) ht
  grind

theorem select {e P T M B : R}
    (hM : (1000000 * 2840913) * M ≤ 1453487 * 2840913 + 33952 * 1000000)
    (ht : 0 ≤ T) (micro : 6 * P + T ≤ 6 * e)
    (geometry : 10 * B ≤ 10 * P + M * T) (competitor : e ≤ B) :
    T = 0 ∧ e = B ∧ P = B := by
  have h := margin (radius hM) ht micro geometry
  have hz : T = 0 := by grind
  subst T
  grind

/-- Exact positive margin for two nonempty pieces.
    x and y denote the square roots of their areas, s the square root of
    their total area. No division or square root approximation is used. -/
theorem strictSplit {x y s : R} (hx : 0 < x) (hy : 0 < y) (hs : 0 ≤ s)
    (hsq : s*s = x*x + y*y) : s < x+y := by
  have hxy := OrderedRing.mul_pos hx hy
  apply Classical.byContradiction
  intro h
  have hp : 0 ≤ x+y := by grind
  have hle : x+y ≤ s := by grind
  have ha := OrderedRing.mul_le_mul_of_nonneg_right hle hp
  have hb := OrderedRing.mul_le_mul_of_nonneg_left hle hs
  have h1 : (x+y)*(x+y) = x*x+y*y+2*(x*y) := by grind
  grind

theorem noSplit {x y s c P : R}
    (hx : 0 < x) (hy : 0 < y) (hs : 0 ≤ s) (hc : 0 < c)
    (hsq : s*s = x*x + y*y)
    (lower : c * (x+y) ≤ P) (upper : P ≤ c*s) : False := by
  have h := OrderedRing.mul_lt_mul_of_pos_left (strictSplit hx hy hs hsq) hc
  grind

/-- A finite-size version with explicit errors in the three estimates. -/
theorem stability {e P T M B a b c : R} (hm : 15 * M < 22) (ht : 0 ≤ T)
    (micro : 6 * P + T ≤ 6 * (e+a))
    (geometry : 10 * B ≤ 10 * (P+b) + M * T) (competitor : e ≤ B+c) :
    T ≤ 50 * (a+b+c) := by
  have h := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt hm) ht
  grind

theorem vertexCover {C D r ε n area δ : R}
    (hc : 0 ≤ C) (he : 0 ≤ ε) (hr : 0 ≤ r)
    (hcount : n ≤ C * δ) (hen : ε * δ ≤ D)
    (hcover : area ≤ r * ε * ε * n) :
    area ≤ r * C * D * ε := by
  have hp := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hr he) he
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hcount hp
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hen
    (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hr hc) he)
  have h3 : r * ε * ε * (C * δ) = r * C * ε * (ε * δ) := by grind
  have h4 : r * C * D * ε = r * C * ε * D := by grind
  grind

end PlanarLJ.Selection
