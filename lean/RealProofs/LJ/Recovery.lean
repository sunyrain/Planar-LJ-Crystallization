import LJ.Sixfold
import LJ.Front
/-!
Section 5.4. Use polygons producing slightly fewer than n sites, then add
a distant block. This version only needs the upper direction of (6), which
is already proved for the concrete pair energy, without the diameter estimate.
-/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


/-- For every fixed tolerance, (18) is needed for tests whose counts
approach n from below. No estimate on F or a minimizer is an input. -/
def Underfilled (B : Bulk R) (root : R → R) (S : Surface R) : Prop :=
  ∀ d : R, 0 < d → Eventually (fun n => ∃ m : Nat, m ≤ n ∧
    natR (n-m) ≤ d^2 * (natR n:R) ∧ ∃ X, admissible m X ∧
      energy B X - natR m * eStar B ≤ (leading B root S + d)*root (natR n))

theorem rootCompare {x y : R} (hy : 0 ≤ y) (hs : x*x ≤ y*y) : x ≤ y := by
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_pos (by grind : 0 < x-y) (by grind : 0 < x+y)
  grind

theorem fillCost {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} (hm : ∀ n, minimum B n (F n))
    {m n : Nat} (hn : 0 < n) (hmn : m ≤ n) {d : R} (hd : 0 < d)
    (hdiff : natR (n-m) ≤ d^2 * (natR n:R))
    {X : Config R} (hx : admissible m X) {C : R}
    (he : energy B X - natR m * eStar B ≤ C*root (natR n)) :
    excess B root F n ≤ C + upperC B*d := by
  have h₀ := (hm m).2 _ hx
  have h₁ := additionExcess hr hb hm m (n-m)
  rw [show m+(n-m)=n by omega] at h₁
  have hp := rootPos hr (natPos hn)
  have h₂ := (hr.2.2.1 _ (natNonneg (n-m))).2
  have h₃ := congrArg (fun x : R => d^2*x) (hr.2.2.1 _ (natNonneg n)).2
  have ht := rootCompare (Preorder.le_of_lt (OrderedRing.mul_pos hd hp))
    (by grind : root (natR (n-m))*root (natR (n-m)) ≤
      d*root (natR n)*(d*root (natR n)))
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left ht (Preorder.le_of_lt (positiveUpper hb))
  apply posCancel hp
  rw [excess,divCancel _ _ hp]
  grind

theorem recoveryUpper {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {S : Surface R} (h : Underfilled B root S)
    {F : Nat → R} (hm : ∀ n, minimum B n (F n)) (r : R) (hr' : 0 < r) :
    Eventually (fun n => excess B root F n < leading B root S + r) := by
  have hp := positiveUpper hb
  obtain ⟨d,hd,_,hd'⟩ := smallStep hr' (by grind : 0 ≤ 1 + upperC B)
  obtain ⟨N,hN⟩ := h d hd
  refine ⟨N+1,?_⟩
  intro n hn
  obtain ⟨m,hmn,hc,X,hx,he⟩ := hN n (by omega)
  have hu := fillCost hr hb hm (by omega : 0 < n) hmn hd hc hx he
  grind

theorem recoveryLimit {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {S : Surface R} (h : Underfilled B root S)
    {F : Nat → R} (hm : ∀ n, minimum B n (F n))
    {f : Nat → Nat} (hf : Increasing f) {e : R}
    (he : limit (fun j => excess B root F (f j)) e) : e ≤ leading B root S := by
  apply Classical.byContradiction
  intro hn
  let d := (e-leading B root S)/2
  have hd : 0 < d := Compact.halfPos (by grind)
  obtain ⟨N,hN⟩ := recoveryUpper hr hb h hm d hd
  obtain ⟨M,hM⟩ := he d hd
  have h₁ := hN (f (N+M)) (Nat.le_trans (by omega) (grows hf (N+M)))
  have h₂ := close_lower (hM (N+M) (by omega))
  have h₃ : 2*d = e-leading B root S := twiceHalf _
  grind

end
end PlanarLJ.Analysis
