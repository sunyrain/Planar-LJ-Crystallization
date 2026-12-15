import LJ.Sequences

/-! A lower bound for the quotient of infinite lattice sums,
using the two innermost coefficient boxes and a termwise tail sign. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

set_option maxHeartbeats 1200000 in
theorem boxTwo {b : R} (hb : 4*b*b = 3) (q : Nat) :
    Zsum b q 2 = 6 + 6*(1/(3:R)^q) + 6*(1/(4:R)^q) +
      4*(1/(7:R)^q) + 2*(1/(12:R)^q) := by
  have h1 : (natR 1:R) = 1 := by change (0:R)+1 = 1; grind
  have h2 : (natR 2:R) = 2 := nr2
  have he : Zsum b q 2 = vsum (shell b 1) (zterm q) + Zsum b q 1 := by
    unfold Zsum
    rw [latticeBox,appendSum]
  have qval : ∀ x y s : R, x*x+x*y+y*y = s → 0 < s →
      zterm q (latticePoint b x y) = 1/s^q := by
    intro x y s hs hp
    change power b q x y = _
    rw [zpowerNonzero hb q x y (by grind),hs]
  rw [he,firstLayer hb]
  have e1 : (axis 1:List R) = [1,-1,0] := by rw [axis,axis,h1]
  have e2 : (axis 2:List R) = [2,-2,1,-1,0] := by rw [axis,e1,h2]
  simp only [shell,h2,e2,e1,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    vsum,List.foldr_cons,List.foldr_nil]
  rw [qval 2 2 12 (by grind) (by grind),
    qval 2 (-2) 4 (by grind) (by grind),
    qval 2 1 7 (by grind) (by grind),
    qval 2 (-1) 3 (by grind) (by grind),
    qval 2 0 4 (by grind) (by grind),
    qval (-2) 2 4 (by grind) (by grind),
    qval (-2) (-2) 12 (by grind) (by grind),
    qval (-2) 1 3 (by grind) (by grind),
    qval (-2) (-1) 7 (by grind) (by grind),
    qval (-2) 0 4 (by grind) (by grind),
    qval 1 2 7 (by grind) (by grind),
    qval (-1) 2 3 (by grind) (by grind),
    qval 0 2 4 (by grind) (by grind),
    qval 1 (-2) 3 (by grind) (by grind),
    qval (-1) (-2) 7 (by grind) (by grind),
    qval 0 (-2) 4 (by grind) (by grind)]
  grind

theorem ratioBoxTwo {b : R} (hb : 4*b*b = 3) :
    21*Zsum b 6 2 ≤ 20*Zsum b 3 2 := by
  rw [boxTwo hb,boxTwo hb]
  have := divCancel 1 ((3:R)^3) (by grind)
  have := divCancel 1 ((3:R)^6) (by grind)
  have := divCancel 1 ((4:R)^3) (by grind)
  have := divCancel 1 ((4:R)^6) (by grind)
  have := divCancel 1 ((7:R)^3) (by grind)
  have := divCancel 1 ((7:R)^6) (by grind)
  have := divCancel 1 ((12:R)^3) (by grind)
  have := divCancel 1 ((12:R)^6) (by grind)
  grind

theorem ratioTail {b : R} (hb : 4*b*b = 3) {k : Nat} (hk : 2 ≤ k) (x : P R)
    (hx : x ∈ shell b k) : 21*zterm 6 x ≤ 20*zterm 3 x := by
  have h1 := shellLower hb k x hx
  have h2 := natOrder (R := R) (by omega : 3 ≤ k+1)
  rw [nr3] at h2
  have h3 := squareMono (by grind : (0:R) ≤ 3) h2
  have h4 := cubeMono (by grind : (0:R) ≤ 2) (by grind : 2 ≤ norm2 x)
  have h5 := cubePos (by grind : 0 < norm2 x)
  have h6 := OrderedRing.mul_pos h5 h5
  have h7 : 0 < (norm2 x)^6 := by grind
  have he : x ≠ origin := by
    intro hh
    rw [hh] at h1
    change _ ≤ 2 * (0*0+0*0:R) at h1
    grind
  rw [zterm,if_neg he,zterm,if_neg he]
  have := divCancel 1 _ h7
  have := congrArg (fun t => (norm2 x)^3*t) (divCancel 1 _ h5)
  apply posCancel h7
  grind

theorem ratioBoxes {b : R} (hb : 4*b*b = 3) {k : Nat} (hk : 2 ≤ k) :
    21*Zsum b 6 k ≤ 20*Zsum b 3 k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 2 ≤ k
    · have h1 := ih h
      have h2 := sumCompare (shell b k) _ _ (ratioTail hb h)
      rw [sum_mul,sum_mul] at h2
      unfold Zsum at *
      rw [latticeBox,appendSum,appendSum]
      grind
    · have he : k = 1 := by omega
      subst k
      exact ratioBoxTwo hb

theorem alphaFloor {B : Bulk R} (hb : B.correct) : 21 ≤ 20 * alpha B := by
  have h : 21*B.z12 ≤ 20*B.z6 := by
    apply Classical.byContradiction
    intro hn
    let d := (21*B.z12-20*B.z6)/21
    have hd : 21*d = 21*B.z12-20*B.z6 := divCancel _ _ (by grind)
    have hp : 0 < d := by grind
    obtain ⟨k,hk⟩ := hb.2.2.2.2.2 d hp
    have h1 := close_lower (hk (k+2) (by omega))
    have h2 := ratioBoxes hb.2.1 (by omega : 2 ≤ k+2)
    have h3 := (Zinterval hb.2.1 (Or.inl rfl) hb.2.2.2.2.1 (k+2)).1
    grind
  have he : B.z12 * alpha B = B.z6 := divCancel _ _ hb.2.2.2.1
  apply posCancel hb.2.2.2.1
  grind

end
end PlanarLJ.Analysis
