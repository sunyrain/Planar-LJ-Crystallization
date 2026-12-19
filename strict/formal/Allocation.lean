import FrontExact

/-! Abstract allocation of the extra swept area from Appendix N.
    Each gap of length t has the capacity (a*t-h)₊. -/
namespace PlanarLJ.Strict
open Std Lean.Grind PlanarLJ.Model PlanarLJ.Analysis PlanarLJ.Geometry
open PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

open Classical
def positivePart (t : R) : R := if 0 ≤ t then t else 0
def gapSum : List R → R
  | [] => 0
  | x :: xs => x + gapSum xs

def caps (a h : R) : List R → R
  | [] => 0
  | x :: xs => positivePart (a*x-h) + caps a h xs

private theorem basic (x : R) :
    0 ≤ positivePart x ∧ x ≤ positivePart x ∧ (positivePart x = x ∨ positivePart x = 0) := by
  unfold positivePart
  split <;> grind

theorem capacity_pair {x y a h : R} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hh : 0 ≤ h) :
    positivePart (a*x-h) + positivePart (a*y-h) ≤ positivePart (a*(x+y)-h) := by
  have := basic (a*x-h)
  have := basic (a*y-h)
  have := basic (a*(x+y)-h)
  have := OrderedRing.mul_nonneg ha hx
  have := OrderedRing.mul_nonneg ha hy
  grind

theorem capacity_list {a h : R} (ha : 0 ≤ a) (hh : 0 ≤ h)
    {xs : List R} (hx : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ gapSum xs ∧ 0 ≤ caps a h xs ∧
    a * gapSum xs - natR xs.length*h ≤ caps a h xs ∧
    caps a h xs ≤ positivePart (a*gapSum xs-h) := by
  induction xs with
  | nil =>
    have := basic (a*0-h)
    have he : (natR ([] : List R).length:R) = 0 := rfl
    rw [he,gapSum,caps]
    grind
  | cons x xs ih =>
    have hx₁ := hx x (List.mem_cons_self ..)
    have hx₂ := ih (fun _ e => hx _ (List.mem_cons_of_mem x e))
    have := capacity_pair hx₁ hx₂.1 ha hh
    have := basic (a*x-h)
    rw [gapSum,caps,List.length_cons,embedSucc]
    clear hx ih
    grind

theorem scaled_allocation {C D : R} (hD : 0 ≤ D) (hC : D ≤ C) :
    ∃ t : R, 0 ≤ t ∧ t ≤ 1 ∧ t*C = D := by
  by_cases p : D = 0
  · exact ⟨0,by grind⟩
  have hd : 0 < D := by grind
  have hc : 0 < C := by grind
  have ht := positiveRatio hd hc
  have he := divCancel D C hc
  have hu : D / C ≤ 1 := by apply posCancel hc; grind
  exact ⟨D/C,by grind⟩

theorem gap_allocation {a h D : R} (ha : 0 ≤ a) (hh : 0 ≤ h) (hd : 0 ≤ D)
    {xs : List R} (hx : ∀ x ∈ xs, 0 ≤ x) (hs : gapSum xs = 1)
    (hc : D ≤ a - natR xs.length*h) :
    ∃ t : R, t*caps a h xs = D ∧
      ∀ ys : List R, (∀ y ∈ ys, 0 ≤ y) →
        0 ≤ t*caps a h ys ∧ t*caps a h ys ≤ positivePart (a*gapSum ys-h) := by
  have hc' : D ≤ caps a h xs := by
    have := (capacity_list ha hh hx).2.2.1
    rw [hs] at this
    clear hx
    grind
  obtain ⟨t,ht,hu,he⟩ := scaled_allocation hd hc'
  refine ⟨t,he,?_⟩
  intro ys hy
  obtain ⟨_,hl,_,hr⟩ := capacity_list ha hh hy
  have := OrderedRing.mul_nonneg ht hl
  have := OrderedRing.mul_le_mul_of_nonneg_right hu hl
  grind

theorem count_bound (k : Nat) (hk : k ≤ 61) :
    107504 + 893 * k < 162000 := by omega

end
end PlanarLJ.Strict

#print axioms PlanarLJ.Strict.capacity_pair
#print axioms PlanarLJ.Strict.capacity_list
#print axioms PlanarLJ.Strict.scaled_allocation
#print axioms PlanarLJ.Strict.gap_allocation
#print axioms PlanarLJ.Strict.count_bound
