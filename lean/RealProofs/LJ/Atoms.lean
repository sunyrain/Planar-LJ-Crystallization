import LJ.Model

/-!
Checks on the same potential and finite configurations as the main target.
The pairwise estimate proves a quadratic bound, not the sharp bulk bound.
-/
namespace PlanarLJ.Model
open Std Lean.Grind
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem potentialSquare (a t : R) : lj a t + 1 = (a/t^3 - 1)^2 := by
  unfold lj
  grind

theorem wellDepth (a t : R) : -1 ≤ lj a t := by
  have hs : 0 ≤ (a/t^3 - 1)^2 := OrderedRing.sq_nonneg
  rw [← potentialSquare] at hs
  grind

theorem wellEquality {a t : R} (ht : 0 < t) : lj a t = -1 ↔ a = t^3 := by
  have h₁ := OrderedRing.mul_pos (OrderedRing.mul_pos ht ht) ht
  have ht3 : t^3 ≠ 0 := by grind
  have hinv := Field.mul_inv_cancel ht3
  have h := potentialSquare a t
  constructor
  · intro he
    have hz : a/t^3 - 1 = 0 := by
      apply Classical.byContradiction
      intro hn
      have hp := OrderedRing.sq_pos hn
      grind
    rw [Field.div_eq_mul_inv] at hz
    have hh := congrArg (fun z => z * t^3) hz
    grind
  · intro he
    rw [he] at h ⊢
    rw [Field.div_eq_mul_inv,hinv] at h
    grind

theorem pairLower (B : Bulk R) (x y : P R) : -1 ≤ pair B x y := by
  unfold pair
  split
  · grind
  · exact wellDepth _ _

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem embedSucc (n : Nat) : (natR (n+1):R) = natR n + 1 := by
  unfold natR
  rw [Window.embed]

theorem energyRowRaw (B : Bulk R) (x : P R) (X : Config R) :
    0 ≤ vsum X (pair B x) + (natR X.length : R) := by
  induction X with
  | nil =>
    change (0:R) ≤ 0 + 0
    grind
  | cons y ys ih =>
    change 0 ≤ pair B x y + vsum ys (pair B x) + natR (ys.length+1)
    rw [embedSucc]
    have h := pairLower B x y
    grind

theorem energyRow (B : Bulk R) (x : P R) (X : Config R) (hx : x ∈ X) :
    1 ≤ vsum X (pair B x) + (natR X.length : R) := by
  induction X with
  | nil => simp at hx
  | cons y ys ih =>
    change 1 ≤ pair B x y + vsum ys (pair B x) + natR (ys.length+1)
    rw [embedSucc]
    cases List.mem_cons.mp hx with
    | inl h =>
      subst y
      have hz : pair B x x = 0 := by simp [pair]
      have hr := energyRowRaw B x ys
      grind
    | inr h =>
      have hr := ih h
      have hp := pairLower B x y
      grind

theorem sumLower {I : Type} (f : I → R) (c : R) (X : List I)
    (h : ∀ x ∈ X, c ≤ f x) : natR X.length * c ≤ vsum X f := by
  induction X with
  | nil =>
    change (0:R) * c ≤ 0
    grind
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hh := h x List.mem_cons_self
    change natR (xs.length+1) * c ≤ f x + vsum xs f
    rw [embedSucc]
    grind

theorem twiceHalf (a : R) : 2 * (a / 2) = a := by
  have hz : (2:R) ≠ 0 := by grind
  have hi := Field.mul_inv_cancel hz
  rw [Field.div_eq_mul_inv]
  grind

/-- Every n-point energy is bounded below by −n(n−1)/2. -/
theorem finiteLower (B : Bulk R) (X : Config R) :
    (natR X.length:R) * (1 - natR X.length) ≤ 2 * energy B X := by
  unfold energy
  rw [twiceHalf]
  apply sumLower
  intro x hx
  have h := energyRow B x X hx
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem pairSymm (B : Bulk R) (x y : P R) : pair B x y = pair B y x := by
  have h : d2 x y = d2 y x := by
    unfold d2 norm2 csub dot
    simp only
    grind
  unfold pair
  rw [h]
  by_cases he : x = y
  · rw [he]
  · simp only [if_neg he, if_neg (Ne.symm he)]

theorem twoAtoms (B : Bulk R) (x y : P R) (hne : x ≠ y) :
    energy B [x,y] = lj (alpha B) (d2 x y) := by
  have hs := pairSymm B y x
  have hx : pair B x x = 0 := by simp [pair]
  have hy : pair B y y = 0 := by simp [pair]
  have hp : pair B x y = lj (alpha B) (d2 x y) := by simp [pair,hne]
  unfold energy vsum
  simp only [List.foldr_cons,List.foldr_nil,hs,hx,hy,hp]
  rw [Field.div_eq_mul_inv]
  have hz : (2:R) ≠ 0 := by grind
  have hi := Field.mul_inv_cancel hz
  grind

theorem twoAtomOptimum (B : Bulk R) (x y : P R) (hne : x ≠ y)
    (hpos : 0 < d2 x y) :
    energy B [x,y] = -1 ↔ alpha B = (d2 x y)^3 := by
  rw [twoAtoms B x y hne]
  exact wellEquality hpos

/-- Strict pressure optimum among uniform dilations, after multiplying
    the per-atom energy by 2 Z₁₂. t denotes the inverse sixth power of
    spacing. This does not compare nonlattice configurations. -/
theorem latticeSquare (B : Bulk R) (t : R) (hz : 0 < B.z12) :
    B.z12 * (B.z12*t^2 - 2*B.z6*t - 2*eStar B) =
      (B.z12*t - B.z6)^2 := by
  have hn : 2 * B.z12 ≠ 0 := by grind
  have hi := Field.mul_inv_cancel hn
  unfold eStar
  rw [Field.div_eq_mul_inv]
  grind

theorem optimalAmongDilations (B : Bulk R) (t : R) (hz : 0 < B.z12) :
    2*eStar B ≤ B.z12*t^2 - 2*B.z6*t := by
  have h := latticeSquare B t hz
  have hsq : 0 ≤ (B.z12*t - B.z6)^2 := OrderedRing.sq_nonneg
  apply Classical.byContradiction
  intro hn
  have hc : B.z12*t^2 - 2*B.z6*t - 2*eStar B < 0 := by grind
  have hp := OrderedRing.mul_neg_of_pos_of_neg hz hc
  rw [h] at hp
  grind
end
end PlanarLJ.Model
