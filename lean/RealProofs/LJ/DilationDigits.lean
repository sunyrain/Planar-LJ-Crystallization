import LJ.DistanceOptimum
/-! Appendix F.7 and E.2. Bounds use the existing kernel-evaluated sums on
the coefficient box of radius 22 and analytic tails in LJ.SharpRatio. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


set_option maxHeartbeats 2400000 in
theorem detailedZIntervals {B : Bulk R} (hb : B.correct) :
    6375873380172 ≤ 10^12 * B.z6 ∧ 10^12 * B.z6 ≤ 6375941684000 ∧
    6009813927732 ≤ 10^12 * B.z12 ∧ 10^12 * B.z12 ≤ 6009813929763 := by
  have h0 : (natR 0:R) = 0 := by change (0:R) = 0; grind
  have h1 : (natR 1:R) = 1 := by change (0:R)+1 = 1; grind
  have h4 : (natR 4:R) = 4 := by change (0:R)+1+1+1+1 = 4; grind
  have h5 : (natR 5:R) = 5 := by change (0:R)+1+1+1+1+1 = 5; grind
  have h6 : (natR 6:R) = 6 := by change (0:R)+1+1+1+1+1+1 = 6; grind
  have h7 : (natR 7:R) = 7 := by change (0:R)+1+1+1+1+1+1+1 = 7; grind
  have h8 : (natR 8:R) = 8 := by change (0:R)+1+1+1+1+1+1+1+1 = 8; grind
  have h9 : (natR 9:R) = 9 := by change (0:R)+1+1+1+1+1+1+1+1+1 = 9; grind
  have n6375873380172 : (natR 6375873380172:R) = 6375873380172 := by
    rw [show 6375873380172 = ((((((((((((6*10+3)*10+7)*10+5)*10+8)*10+7)*10+3)*10+3)*10+8)*10+0)*10+1)*10+7)*10+2) by decide]
    simp only [natAdd,natMul,nrTen,h6,nr3,h7,h5,h8,h0,h1,nr2]
    grind
  have n6375873382196 : (natR 6375873382196:R) = 6375873382196 := by
    rw [show 6375873382196 = ((((((((((((6*10+3)*10+7)*10+5)*10+8)*10+7)*10+3)*10+3)*10+8)*10+2)*10+1)*10+9)*10+6) by decide]
    simp only [natAdd,natMul,nrTen,h6,nr3,h7,h5,h8,nr2,h1,h9]
    grind
  have n6009813927732 : (natR 6009813927732:R) = 6009813927732 := by
    rw [show 6009813927732 = ((((((((((((6*10+0)*10+0)*10+9)*10+8)*10+1)*10+3)*10+9)*10+2)*10+7)*10+7)*10+3)*10+2) by decide]
    simp only [natAdd,natMul,nrTen,h6,h0,h9,h8,h1,nr3,nr2,h7]
    grind
  have n6009813929756 : (natR 6009813929756:R) = 6009813929756 := by
    rw [show 6009813929756 = ((((((((((((6*10+0)*10+0)*10+9)*10+8)*10+1)*10+3)*10+9)*10+2)*10+9)*10+7)*10+5)*10+6) by decide]
    simp only [natAdd,natMul,nrTen,h6,h0,h9,h8,h1,nr3,nr2,h7,h5]
    grind
  obtain ⟨e1,e2,e3,e4⟩ := exactBoxes
  have ⟨h1,h2⟩ := encloseBox hb.2.1 22 3 (10^12)
  have ⟨h3,h4⟩ := encloseBox hb.2.1 22 6 (10^12)
  rw [e1,n6375873380172,natPower,nrTen] at h1
  rw [e2,n6375873382196,natPower,nrTen] at h2
  rw [e3,n6009813927732,natPower,nrTen] at h3
  rw [e4,n6009813929756,natPower,nrTen] at h4
  have h5 := (Zinterval hb.2.1 (Or.inl rfl) hb.2.2.2.2.1 22).1
  have h6 := (Zinterval hb.2.1 (Or.inr rfl) hb.2.2.2.2.2 22).1
  have h7 := tightTail hb.2.1 (Or.inl ⟨rfl,rfl⟩) hb.2.2.2.2.1
  have h8 := tightTail hb.2.1 (Or.inr ⟨rfl,rfl⟩) hb.2.2.2.2.2
  have := divCancel 16 ((22:R)^4) (by grind)
  grind

theorem dilationDigits {B : Bulk R} (hb : B.correct) :
    3043903 < 10^7 * (-36*eStar B*(1/20)^2) ∧
    10^7 * (-36*eStar B*(1/20)^2) < 3043969 := by
  have ⟨h1,h2,h3,h4⟩ := detailedZIntervals hb
  have h5 := squareMono (by grind : (0:R) ≤ 6375873380172) h1
  have h6 := squareMono (by grind : 0 ≤ 10^12*B.z6) h2
  have hp := hb.2.2.2.1
  have he : 2*B.z12 * eStar B = -B.z6^2 := divCancel _ _ (by grind)
  have hm : 10^7 * (-36*eStar B*(1/20)^2) = -900000 * eStar B := by grind
  rw [hm]
  constructor
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (by grind : -900000 * eStar B ≤ 3043903) (Preorder.le_of_lt hp)
    grind
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (by grind : 3043969 ≤ -900000 * eStar B) (Preorder.le_of_lt hp)
    grind

end
end PlanarLJ.Analysis
