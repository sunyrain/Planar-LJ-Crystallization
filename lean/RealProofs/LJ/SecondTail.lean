import LJ.Rows
/-! The error from the last fibre and the ends is summable uniformly
in the cell length. A coarse second moment is enough here. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


def squareMoment (B : Bulk R) (p : P R) := norm2 p * frozenWeight B p

theorem weightNonneg (B : Bulk R) (p : P R) : 0 ≤ frozenWeight B p :=
  (Compact.absBounds _).2.2

theorem squareMomentNonneg (B : Bulk R) (p : P R) : 0 ≤ squareMoment B p :=
  OrderedRing.mul_nonneg (normNonnegative p) (weightNonneg B p)

theorem shellMoment {B : Bulk R} (hb : B.correct) (k : Nat)
    (p : P R) (hp : p ∈ shell B.b k) :
    (natR (k+1))^4*squareMoment B p ≤ 64 := by
  have h := shellLower hb.2.1 k p hp
  have h0 := geOne (R := R) k
  have h1 := squareMono (by grind : (0:R) ≤ 1) h0
  have hn : p ≠ origin := by intro he; rw [he,normOrigin] at h; grind
  have h2 : 1 ≤ norm2 p := by
    rcases firstOrLarger hb.2.1 (shellLattice _ _ hp) hn with a|a <;> grind
  have hw := (frozenWeightBounds hb h2).2
  have h3 := squareMono (OrderedRing.mul_nonneg (natNonneg _) (natNonneg _)) h
  have h4 := OrderedRing.mul_le_mul_of_nonneg_right h3 (squareMomentNonneg B p)
  unfold squareMoment at *
  grind

theorem squareMomentBound {B : Bulk R} (hb : B.correct) (j : Nat) :
    boxSum B.b (squareMoment B) j ≤ 768 := by
  have he : boxSum B.b (squareMoment B) j + err j ≤ 768 := by
    induction j with
    | zero =>
      have hz : boxSum B.b (squareMoment B) 0 = 0 := by
        change norm2 origin*frozenWeight B origin + 0 = 0
        rw [normOrigin]; grind
      rw [hz,err,nr2,show (natR 1:R) = 1 by change (0:R)+1 = 1; grind]
      grind
    | succ k ih =>
      have ht := sumUpperScaled (shell B.b k) (squareMoment B)
        (natR (k+1)^4) 64 (shellMoment hb k)
      rw [shellLength,embedEight] at ht
      have hn : 0 ≤ vsum (shell B.b k) (squareMoment B) := by
        rw [← sum_zero (shell B.b k)]
        exact sumCompare _ _ _ (fun p _ => squareMomentNonneg B p)
      have hs := errStep (geOne k) hn ht
      have herr : vsum (shell B.b k) (squareMoment B) ≤ err k - err (k+1) := by
        unfold err
        rw [embedSucc (k+2),embedSucc (k+1)]
        rw [show (natR (k+1):R)+1+1 = natR (k+1)+2 by grind]; exact hs
      unfold boxSum at *
      rw [latticeBox,appendSum]
      grind
  have := errPos (R := R) j
  grind

theorem rowTailVanish {root : R → R} (hr : RealField R root) (C : R) :
    Eventually (fun j => C*err j ≤ 1) := by
  obtain ⟨m,hm⟩ := hr.2.1 (1536*C)
  refine ⟨m,?_⟩
  intro j hj
  have h1 := natOrder (R := R) (by omega : m ≤ j+1)
  have h2 := geOne (R := R) (j+1)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left h2 (natNonneg (j+1))
  have h4 := OrderedRing.mul_pos (natPos (R := R) (by omega : 0 < j+1))
    (natPos (by omega : 0 < j+2))
  apply posCancel h4
  have := congrArg (fun x => C*x) (divCancel 1536 _ h4)
  unfold err; grind

end
end PlanarLJ.Analysis
