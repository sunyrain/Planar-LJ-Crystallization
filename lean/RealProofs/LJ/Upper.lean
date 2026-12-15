import LJ.Physical

/-!
An actual O(√N) one-sided bound on the free minimum at every N,
obtained from a finite block and monotonicity under addition of a distant
site. It does not identify the sharp Wulff coefficient.
-/
namespace PlanarLJ.Grid
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Localization
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem floorRoot (n : Nat) : ∃ m, m*m ≤ n ∧ n ≤ m*m+2*m := by
  induction n with
  | zero => exact ⟨0,by decide⟩
  | succ n ih =>
    obtain ⟨m,h1,h2⟩ := ih
    by_cases he : n = m*m+2*m
    · have hh : (m+1)*(m+1) = m*m+2*m+1 := by grind
      exact ⟨m+1,by omega⟩
    · exact ⟨m,by omega⟩

theorem natOrder {i j : Nat} (h : i ≤ j) : (natR i:R) ≤ natR j := by
  by_cases he : i = j
  · subst j; exact le_refl _
  · exact Preorder.le_of_lt (Existence.coordsIncreasing (by omega))

omit [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem boundedFirst (X : Config R) : ∃ u : R, ∀ x ∈ X, x.1 ≤ u := by
  induction X with
  | nil => exact ⟨0,by simp⟩
  | cons x X ih =>
    obtain ⟨u,h⟩ := ih
    cases le_total (a := x.1) (b := u) with
    | inl hl =>
      refine ⟨u,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h'
      · exact hl
      · exact h y h'
    | inr hr =>
      refine ⟨x.1,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h'
      · exact le_refl _
      · exact le_trans (h y h') hr

theorem distantPair {a t : R} (ha : 0 < a) (ht : a+1 ≤ t) : lj a t < 0 := by
  have h0 : 0 < t := by grind
  have h1 := cubeMono (by grind : (0:R) ≤ 1) (by grind : 1 ≤ t)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right (by grind : 1 ≤ t) (Preorder.le_of_lt h0)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right (by grind : 1 ≤ t)
    (Preorder.le_of_lt (OrderedRing.mul_pos h0 h0))
  have hi := divCancel a _ (cubePos h0)
  have hp := ratioPositive ha h0
  have hr : a/t^3 ≤ 1 := by apply posCancel (cubePos h0); grind
  have hh := OrderedRing.mul_le_mul_of_nonneg_right hr (Preorder.le_of_lt hp)
  unfold lj
  grind

theorem distant (B : Bulk R) (hb : B.correct) (X : Config R) :
    ∃ p, p ∉ X ∧ ∀ x ∈ X, pair B p x < 0 := by
  obtain ⟨u,hu⟩ := boundedFirst X
  let p : P R := (u+alpha B+1,0)
  have ha := alphaPositive B hb
  have hne : p ∉ X := by
    intro h
    have hh : u+alpha B+1 ≤ u := hu p h
    grind
  refine ⟨p,hne,?_⟩
  intro x hx
  have hpx : p ≠ x := fun e => hne (e.symm ▸ hx)
  rw [pair,if_neg hpx]
  apply distantPair ha
  have h1 := hu x hx
  have h2 := squareMono (by grind : (0:R) ≤ alpha B+1)
    (by grind : alpha B+1 ≤ u+alpha B+1-x.1)
  have h3 := OrderedRing.sq_nonneg (a := x.2)
  have h4 := OrderedRing.sq_nonneg (a := alpha B)
  unfold p d2 norm2 csub dot
  simp only
  grind

theorem addOne (B : Bulk R) (p : P R) (X : Config R) :
    energy B (p::X) = energy B X + vsum X (pair B p) := by
  have h : vsum X (fun x => pair B x p) = vsum X (pair B p) := by
    apply congrArg (vsum X)
    funext x
    exact pairSymm B x p
  have he : 2*energy B (p::X) = 2*energy B X + 2*vsum X (pair B p) := by
    unfold energy
    rw [twiceHalf,twiceHalf]
    change (pair B p p + vsum X (pair B p)) +
        vsum X (fun x => pair B x p + vsum X (pair B x)) =
        vsum X (fun x => vsum X (pair B x)) + 2*vsum X (pair B p)
    have hz : pair B p p = 0 := by simp [pair]
    rw [sum_add,h]
    grind
  grind

theorem freeMono {B : Bulk R} (hb : B.correct) {F : Nat → R} (hm : ∀ n, minimum B n (F n))
    {i j : Nat} (hij : i ≤ j) : F j ≤ F i := by
  have hs : ∀ n, F (n+1) ≤ F n := by
    intro n
    obtain ⟨X,⟨hnd,hlen⟩,he⟩ := (hm n).1
    obtain ⟨p,hp,hx⟩ := distant B hb X
    have h := (hm (n+1)).2 (p::X) ⟨List.nodup_cons.mpr ⟨hp,hnd⟩,by rw [List.length_cons,hlen]⟩
    have hh := sumCompare X (pair B p) (fun _ => 0) (fun x hx' => Preorder.le_of_lt (hx x hx'))
    rw [sum_zero] at hh
    rw [addOne,he] at h
    grind
  induction j with
  | zero => have he : i = 0 := by omega
            rw [he]; exact le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]; exact le_refl _
    · exact le_trans (hs j) (ih (by omega))

theorem blockValid {b : R} (hb : 4*b*b = 3) (m : Nat) :
    admissible (m*m) (realBlock b m false) := by
  refine ⟨?_,by rw [realBlock,List.length_map,Window.blockCount]⟩
  by_cases hm : 0 < m
  · have hn := (validBlocks hb m hm).1.1
    rw [realBlocks,Window.blocks,List.map_append,List.nodup_append] at hn
    exact hn.1
  · have he : m = 0 := by omega
    subst m
    exact List.nodup_nil

theorem negativeBulk {B : Bulk R} (hb : B.correct) : eStar B < 0 := by
  have h1 := hb.2.2.1
  have h2 := hb.2.2.2.1
  have hn := OrderedRing.sq_pos (by grind : B.z6 ≠ 0)
  have ht : 0 < 2*B.z12 := by grind
  have hc : 2*B.z12*eStar B = -(B.z6^2) := divCancel _ _ ht
  apply Classical.byContradiction
  intro hh
  have h := OrderedRing.mul_nonneg (Preorder.le_of_lt ht) (by grind : 0 ≤ eStar B)
  grind

def upperC (B : Bulk R) := faceCost B - 2*eStar B

theorem positiveUpper {B : Bulk R} (hb : B.correct) : 0 < upperC B := by
  have h := negativeBulk hb
  have ha := alphaPositive B hb
  have hs := OrderedRing.sq_nonneg (a := alpha B)
  unfold upperC faceCost
  grind

theorem surfaceUpper {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {F : Nat → R} (hm : ∀ n, minimum B n (F n)) (n : Nat) :
    F n - natR n * eStar B ≤ upperC B * root (natR n) := by
  obtain ⟨m,hlo,hhi⟩ := floorRoot n
  have h1 := natOrder (R := R) hlo
  have h2 := natOrder (R := R) hhi
  rw [natMul] at h1
  rw [natAdd,natMul,natMul] at h2
  have hh : (natR 2:R) = 2 := by change (0:R)+1+1 = 2; grind
  rw [hh] at h2
  obtain ⟨hp,he⟩ := hr.2.2.1 _ (natNonneg n)
  have hl : natR m ≤ root (natR n) := by
    apply Classical.byContradiction
    intro hn
    have ht := OrderedRing.mul_pos (by grind : 0 < natR m - root (natR n))
      (by grind : 0 < natR m + root (natR n))
    grind
  have hu := OrderedRing.mul_le_mul_of_nonneg_left hl (Preorder.le_of_lt (positiveUpper hb))
  have hd := OrderedRing.mul_le_mul_of_nonneg_right h2 (by have := negativeBulk hb; grind : 0 ≤ -eStar B)
  have hmon := freeMono hb hm hlo
  have hc := (hm (m*m)).2 _ (blockValid hb.2.1 m)
  have hf := (blockSurface B hb m false).2
  have hx := alphaPositive B hb
  have ht := OrderedRing.sq_nonneg (a := alpha B)
  have hfa : 0 ≤ faceCost B := by unfold faceCost; grind
  have hmp := OrderedRing.mul_nonneg hfa (natNonneg m)
  unfold upperC at *
  grind

/-- A closed partial result including convergence, attainment and a
    one-sided surface-order bound for the unrestricted free minima. -/
theorem finiteAndSurface {root : R → R} (hr : RealField R root) :
    ∃ (B : Bulk R) (F : Nat → R) (C : R), B.correct ∧ 0 < C ∧
      (∀ n, minimum B n (F n)) ∧
      (∀ n, F n - natR n * eStar B ≤ C * root (natR n)) ∧
      ¬allEdgeClaim B := by
  obtain ⟨B,hb⟩ := bulkExists hr
  obtain ⟨F,hF⟩ := Existence.minimumSequence hr hb
  exact ⟨B,F,upperC B,hb,positiveUpper hb,hF,surfaceUpper hr hb hF,refuteAllEdges B hb⟩

end
end PlanarLJ.Grid
