import LJ.Cell

/-!
All non-diagonal lattice pairs have nonpositive energy. A coarse
quotient bound is proved here directly from the lattice series,
without externally supplied decimal enclosures.
-/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem flatOrigin (b : R) : latticePoint b 0 0 = origin := by
  unfold latticePoint origin
  rw [Field.div_eq_mul_inv]
  apply Prod.ext <;> simp only <;> grind

theorem zpowerNonzero {b : R} (hb : 4*b*b = 3) (q : Nat) (x y : R)
    (h : 0 < x*x+x*y+y*y) : power b q x y = 1/(x*x+x*y+y*y)^q := by
  have h1 := triMetric hb x y
  have hn : latticePoint b x y ≠ origin := by
    intro he
    rw [he] at h1
    change 0*0+0*0 = x*x+x*y+y*y at h1
    grind
  simp only [power,zterm,if_neg hn,h1]

theorem firstLayer {b : R} (hb : 4*b*b = 3) (q : Nat) :
    Zsum b q 1 = 6 + 2*(1/(3:R)^q) := by
  have ht : (natR 1:R) = 1 := by change (0:R)+1 = 1; grind
  have he : ∀ x y : R, x*x+x*y+y*y = 1 → power b q x y = 1 := by
    intro x y h
    rw [zpowerNonzero hb q x y (by grind),h]
    have hq : (1:R)^q = 1 := by
      induction q with
      | zero => grind
      | succ q ih => rw [Semiring.pow_succ]; grind
    rw [hq]
    have := divCancel 1 (1:R) (by grind)
    grind
  have ho : power b q 0 0 = 0 := by simp [power,flatOrigin,zterm]
  have hh : ∀ x y : R, x*x+x*y+y*y = 3 → power b q x y = 1/(3:R)^q := by
    intro x y h
    rw [zpowerNonzero hb q x y (by grind),h]
  rw [← rectEq,rect,show (axis 1:List R) = [1,-1,0] by rw [axis,ht,axis]]
  simp only [vsum,List.foldr_cons,List.foldr_nil]
  rw [he 1 (-1) (by grind),he 1 0 (by grind),he (-1) 1 (by grind),
    he (-1) 0 (by grind),he 0 1 (by grind),he 0 (-1) (by grind),ho,
    hh 1 1 (by grind),hh (-1) (-1) (by grind)]
  grind

theorem weightSix {b : R} (hb : 4*b*b = 3) (k : Nat) (p : P R) (hp : p ∈ shell b k) :
    (natR (k+1):R)^6 * zterm 3 p ≤ 8 := by
  have h := shellLower hb k p hp
  have ht := geOne (R := R) k
  have ht2 := OrderedRing.mul_le_mul_of_nonneg_right ht (natNonneg (k+1))
  have hl : 0 < norm2 p := by grind
  have hn : p ≠ origin := by
    intro he
    rw [he] at hl
    change (0:R) < 0*0+0*0 at hl
    grind
  rw [zterm,if_neg hn]
  have h1 := cubeMono (OrderedRing.mul_nonneg (natNonneg _) (natNonneg _)) h
  have h2 := cubePos hl
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right h1 (Preorder.le_of_lt (invPositive h2))
  have hv := divCancel 1 _ h2
  grind

theorem telescopeSix {t a : R} (ht : 1 ≤ t) (ha : 0 ≤ a)
    (h : (t+1)^6*a ≤ 8*(8*(t+1))) :
    a ≤ 4/t - 4/(t+1) := by
  have ht0 : 0 < t := by grind
  have ht1 : 0 < t+1 := by grind
  have h1 := OrderedRing.sq_nonneg (a := t-1)
  have h2 : 4*t ≤ (t+1)^2 := by grind
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right
    (by grind : 4 ≤ (t+1)^2) (by grind : 0 ≤ (t+1)^2)
  have h4 : 16*t ≤ (t+1)^4 := by grind
  have h5 := OrderedRing.mul_le_mul_of_nonneg_right h4
    (OrderedRing.mul_nonneg (Preorder.le_of_lt ht1) ha)
  have h6 : (t+1)^5*a ≤ 64 := by apply posCancel ht1; grind
  have h7 := congrArg (fun z => (t+1)*z) (divCancel 4 t ht0)
  have h8 := congrArg (fun z => t*z) (divCancel 4 (t+1) ht1)
  apply posCancel (OrderedRing.mul_pos ht0 ht1)
  grind

theorem partialSix {b : R} (hb : 4*b*b = 3) (k : Nat) :
    Zsum b 3 (k+1) + 4/natR (k+1) ≤ 12 := by
  induction k with
  | zero =>
    rw [firstLayer hb]
    have h : (natR 1:R) = 1 := by change (0:R)+1 = 1; grind
    have h1 := divCancel 4 (1:R) (by grind)
    have h2 := divCancel 1 ((3:R)^3) (by grind)
    rw [h]
    grind
  | succ k ih =>
    have ht := geOne (R := R) k
    have hp := positiveSum (shell b (k+1)) (zterm 3) (by rw [shellLength]; omega)
      (fun p h => (shellEstimate hb (k+1) p h (Or.inl rfl)).1)
    have hu := sumUpperScaled (shell b (k+1)) (zterm 3) (natR (k+2)^6)
      8 (weightSix hb (k+1))
    rw [shellLength,embedEight,embedSucc (k+1)] at hu
    have h1 := telescopeSix ht (Preorder.le_of_lt hp) hu
    have he : Zsum b 3 (k+2) = vsum (shell b (k+1)) (zterm 3) + Zsum b 3 (k+1) := by
      unfold Zsum
      rw [latticeBox,appendSum]
    rw [he,embedSucc (k+1)]
    grind

theorem z6Ceiling {B : Bulk R} (hb : B.correct) : B.z6 ≤ 12 := by
  have hlim : limit (fun _ : Nat => (12:R)) 12 := by
    intro d hd
    refine ⟨0,?_⟩
    intro n _
    unfold close modR
    split <;> grind
  apply limitOrder hb.2.2.2.2.1 hlim
  intro n
  cases n with
  | zero => rw [Zzero]; grind
  | succ k =>
    have h := partialSix hb.2.1 k
    have ht := geOne (R := R) k
    have hp : 0 ≤ 4/(natR (k+1):R) := by
      have hpos : 0 < (natR (k+1):R) := by grind
      apply posCancel hpos
      rw [divCancel _ _ hpos]
      grind
    grind

theorem alphaTwo {B : Bulk R} (hb : B.correct) : alpha B ≤ 2 := by
  have h6 := z6Ceiling hb
  have h12 := (Zinterval hb.2.1 (Or.inr rfl) hb.2.2.2.2.2 1).1
  rw [firstLayer hb.2.1] at h12
  have h3 := invPositive (by grind : (0:R) < 3^6)
  have he : B.z12 * alpha B = B.z6 := divCancel _ _ hb.2.2.2.1
  apply posCancel hb.2.2.2.1
  grind

theorem latticeAttract {B : Bulk R} (hb : B.correct) {x y : P R}
    (hx : Lattice B.b x) (hy : Lattice B.b y) : pair B x y ≤ 0 := by
  by_cases he : x = y
  · simp only [pair,if_pos he]
    exact le_refl _
  have hd := latticeSep hb.2.1 hx hy he
  have h3 := cubeMono (by grind : (0:R) ≤ 1) hd
  have hp := coeffPos hb x y
  have h := OrderedRing.mul_le_mul_of_nonneg_right h3 hp
  have ha := alphaTwo hb
  have hv := coeffPoly B x y he
  have hh := OrderedRing.mul_le_mul_of_nonneg_right (by grind : coeff B x y ≤ 2) hp
  rw [pairCoeff]
  grind

end
end PlanarLJ.Analysis
