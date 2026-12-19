import FrontExact

/-! Equivalence of the two escape-budget conditions in Appendix L.
The analytical input is a uniform square-root lower bound on the split cost.
It enters below in its squared form, k ≤ G * cost^2. -/
namespace PlanarLJ.Strict

open Std Lean.Grind PlanarLJ.Model PlanarLJ.Analysis PlanarLJ.Geometry
open PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def AllSplits (cost : Nat → Nat → R) (h : Nat → R) : Prop :=
  ∀ C : R, 0 < C → Eventually (fun n => ∀ k : Nat, 1 ≤ k → 2*k ≤ n →
    C*natR k < (natR n)^2*(cost n k-h n))

def BestSplit (b h : Nat → R) : Prop :=
  ∀ C : R, 0 < C → Eventually (fun n => C < (natR n)^2*(b n-h n))

theorem small_fragment {n k a t C U G : R}
    (hn : 0 < n) (hk : 0 ≤ k) (hkn : k ≤ n) (hc : C ≤ n)
    (ht : t ≤ U) (ha : 0 ≤ a) (hg : 0 ≤ G)
    (hs : k ≤ G*a^2) (hd : n^2*(a-t) ≤ C*k) :
    k ≤ G*(U+1)^2 := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hc hk
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hkn (Preorder.le_of_lt hn)
  have h₃ : a-t ≤ 1 := by
    apply posCancel (OrderedRing.mul_pos hn hn)
    grind
  have h₄ := squareMono ha (by grind : a ≤ U+1)
  have := OrderedRing.mul_le_mul_of_nonneg_left h₄ hg
  grind

set_option maxHeartbeats 1000000 in
theorem split_criterion {cost : Nat → Nat → R} {b h : Nat → R}
    (arch : ∀ a : R, ∃ n : Nat, a < natR n)
    {U G : R} (hU : 0 < U) (hG : 0 < G)
    (hu : ∀ n, 2 ≤ n → b n ≤ U)
    (attain : ∀ n, 2 ≤ n → ∃ k, 1 ≤ k ∧ 2*k ≤ n ∧ cost n k = b n)
    (lower : ∀ n k, 1 ≤ k → 2*k ≤ n → b n ≤ cost n k ∧
       0 ≤ cost n k ∧ natR k ≤ G*(cost n k)^2) :
    AllSplits cost h ↔ BestSplit b h := by
  constructor
  · intro all C hC
    obtain ⟨N,hN⟩ := all C hC
    refine ⟨N+2,?_⟩
    intro n hn
    obtain ⟨k,hk,hl,ha⟩ := attain n (by omega)
    have h₁ := hN n (by omega) k hk hl
    have h₂ := natOrder (R:=R) hk
    have he : (natR 1:R) = 1 := by
      change (natR (0+1):R) = 1
      rw [embedSucc]
      show (0:R)+1 = 1
      grind
    have := OrderedRing.mul_le_mul_of_nonneg_left h₂ (Preorder.le_of_lt hC)
    rw [ha] at h₁
    rw [he] at this
    have e1 := (show ∀ x : R, x * 1 = x from fun x => by clear all hN hu lower arch attain; grind)
    rw [e1] at this
    exact Preorder.lt_of_le_of_lt this h₁
  · intro best C hC
    have h₀ : 0 < U+1 := by grind only
    have hv := OrderedRing.mul_pos hG (OrderedRing.mul_pos h₀ h₀)
    have hw := OrderedRing.mul_pos hC hv
    obtain ⟨N,hN⟩ := best (C*(G*(U+1)^2)) (by grind only)
    obtain ⟨m,hm⟩ := arch C
    refine ⟨N+m+2,?_⟩
    intro n hn k hk hl
    obtain ⟨hl₁,hl₂,hl₃⟩ := lower n k hk hl
    have h₁ := hN n (by omega)
    have h₂ := natOrder (R:=R) (show m ≤ n by omega)
    have hn0 : 0 < (natR n:R) := Preorder.lt_of_lt_of_le (Preorder.lt_trans hC hm) h₂
    clear arch lower attain best hN
    have hn2 := OrderedRing.mul_pos hn0 hn0
    have ht : h n ≤ U := by
      have hx := hu n (by omega)
      apply Classical.byContradiction
      intro e
      have := OrderedRing.mul_pos hn2 (by grind : 0 < h n-b n)
      grind
    have ht' := OrderedRing.mul_le_mul_of_nonneg_left hl₁ (Preorder.le_of_lt hn2)
    apply Classical.byContradiction
    intro e
    have h₃ := small_fragment hn0 (natNonneg k) (natOrder (by omega))
      (by grind : C ≤ natR n) ht hl₂ (Preorder.le_of_lt hG) hl₃
      (by grind : (natR n)^2*(cost n k-h n) ≤ C*natR k)
    have := OrderedRing.mul_le_mul_of_nonneg_left h₃ (Preorder.le_of_lt hC)
    grind

end
end PlanarLJ.Strict

#print axioms PlanarLJ.Strict.small_fragment
#print axioms PlanarLJ.Strict.split_criterion
