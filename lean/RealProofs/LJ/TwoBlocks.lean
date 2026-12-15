import LJ.Grid
import LJ.Attainment

/-!
A concrete surface-order test sequence: two m by m triangular blocks.
The energy here is the energy of Model. No lower bound on the
ground-state energy or hypothesis about the two blocks is used.
-/
namespace PlanarLJ.Grid
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Localization
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem natMul (m n : Nat) : (natR (m*n):R) = natR m * natR n := by
  induction n with
  | zero => rw [Nat.mul_zero]; change (0:R) = natR m * 0; grind
  | succ n ih => rw [Nat.mul_succ,natAdd,embedSucc,ih]; grind

theorem natGe {m : Nat} (hm : 0 < m) : 1 ≤ (natR m:R) := by
  cases m with
  | zero => omega
  | succ m => exact geOne m

theorem blockLoc {m : Nat} {b : R} {s : Bool} {x : P R} (hx : x ∈ realBlock b m s) :
    ∃ i j, x = loc b m s i j := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact ⟨i,j,planeLocation b m s i j⟩

theorem crossDistance (B : Bulk R) (hb : B.correct) (m : Nat) (x y : P R)
    (hx : x ∈ realBlock B.b m false) (hy : y ∈ realBlock B.b m true) :
    (natR m:R)*natR m ≤ d2 x y := by
  obtain ⟨i,j,rfl⟩ := blockLoc hx
  obtain ⟨k,l,rfl⟩ := blockLoc hy
  have h1 := OrderedRing.mul_nonneg (Preorder.le_of_lt hb.1) (natNonneg (R := R) j)
  have h2 := OrderedRing.mul_nonneg (Preorder.le_of_lt hb.1) (natNonneg (R := R) l)
  have h3 := OrderedRing.mul_nonneg (Preorder.le_of_lt hb.1) (natNonneg (R := R) m)
  have h4 := squareMono (by grind : 0 ≤ 2*B.b*natR m)
    (by grind : 2*B.b*natR m ≤ B.b*natR j+B.b*(2*natR m+natR l))
  have h5 := congrArg (fun z => z*(natR m:R)*natR m) hb.2.1
  have h6 : 0 ≤ (natR i+natR j/2-(natR k+natR l/2):R)^2 := OrderedRing.sq_nonneg
  have h7 : 0 ≤ (natR m:R)^2 := OrderedRing.sq_nonneg
  simp only [d2,norm2,dot,csub,loc,Bool.false_eq_true,↓reduceIte]
  grind

theorem crossLJ {t a s : R} (ht : 1 ≤ t) (ha : 0 < a) (hs : t*t ≤ s) :
    -(2*a) ≤ t^4*lj a s ∧ t^4*lj a s ≤ a^2 := by
  have ht0 : 0 ≤ t := by grind
  have hn := OrderedRing.mul_le_mul_of_nonneg_right ht ht0
  have hs0 : 0 < s := by grind
  have h1 := cubeMono (OrderedRing.mul_nonneg ht0 ht0) hs
  have h2 := squareMono (by grind : (0:R) ≤ 1) (by grind : 1 ≤ t*t)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right (by grind : (1:R) ≤ t*t)
    (by grind : (0:R) ≤ t^4)
  have hu : t^4 ≤ s^3 := by grind
  let u := a/s^3
  have hp : 0 < u := ratioPositive ha hs0
  have he : s^3*u = a := divCancel _ _ (cubePos hs0)
  have h4 := OrderedRing.mul_le_mul_of_nonneg_right hu (Preorder.le_of_lt hp)
  have h5 := OrderedRing.mul_le_mul_of_nonneg_right (by grind : (1:R) ≤ t^4) (Preorder.le_of_lt hp)
  have h6 := OrderedRing.mul_le_mul_of_nonneg_right (by grind : t^4*u ≤ a) (Preorder.le_of_lt hp)
  have h7 := OrderedRing.mul_le_mul_of_nonneg_left (by grind : u ≤ a) (Preorder.le_of_lt ha)
  have h8 := OrderedRing.mul_nonneg (by grind : (0:R) ≤ t^4) (OrderedRing.sq_nonneg (a := u))
  change -(2*a) ≤ t^4*(u^2-2*u) ∧ t^4*(u^2-2*u) ≤ a^2
  grind

theorem scaledDouble {I J : Type} (X : List I) (Y : List J) (f : I → J → R)
    (a c : R) (h : ∀ x ∈ X, ∀ y ∈ Y, a*f x y ≤ c) :
    a*vsum X (fun x => vsum Y (f x)) ≤ c*natR Y.length*natR X.length :=
  sumUpperScaled X _ _ _ (fun x hx => sumUpperScaled Y _ _ _ (h x hx))

def crossTotal (B : Bulk R) (m : Nat) :=
  vsum (realBlock B.b m false) (fun x => vsum (realBlock B.b m true) (pair B x))

theorem crossBound (B : Bulk R) (hb : B.correct) (m : Nat) (hm : 0 < m) :
    -(2*alpha B) ≤ crossTotal B m ∧ crossTotal B m ≤ (alpha B)^2 := by
  let t : R := natR m
  have ht : 1 ≤ t := natGe hm
  have ht0 : 0 < t := by grind
  have ht2 := OrderedRing.mul_pos ht0 ht0
  have ht4 : 0 < t^4 := by have := OrderedRing.mul_pos ht2 ht2; grind
  let X := realBlock B.b m false
  let Y := realBlock B.b m true
  have h : ∀ x ∈ X, ∀ y ∈ Y,
      -(2*alpha B) ≤ t^4*pair B x y ∧ t^4*pair B x y ≤ (alpha B)^2 := by
    intro x hx y hy
    have hd := crossDistance B hb m x y hx hy
    have hne : x ≠ y := by
      intro he
      have hz : d2 x y = 0 := by
        rw [he]
        unfold d2 norm2 dot csub
        simp only
        grind
      have hp : 0 < (natR m:R)*natR m := ht2
      grind
    rw [pair,if_neg hne]
    exact crossLJ ht (alphaPositive B hb) hd
  have hi := scaledDouble X Y (pair B) (t^4) ((alpha B)^2)
    (fun x hx y hy => (h x hx y hy).2)
  have lo := scaledDouble X Y (pair B) (-(t^4)) (2*alpha B)
    (fun x hx y hy => by have := (h x hx y hy).1; grind)
  have lx : (natR X.length:R) = t*t := by
    simp only [X,realBlock,List.length_map,Window.blockCount,natMul,t]
  have ly : (natR Y.length:R) = t*t := by
    simp only [Y,realBlock,List.length_map,Window.blockCount,natMul,t]
  rw [lx,ly] at hi lo
  change t^4*crossTotal B m ≤ _ at hi
  change -(t^4)*crossTotal B m ≤ _ at lo
  exact ⟨posCancel ht4 (by grind),posCancel ht4 (by grind)⟩

theorem combinedEnergy (B : Bulk R) (m : Nat) :
    energy B (realBlocks B.b m) = energy B (realBlock B.b m false) +
      energy B (realBlock B.b m true) + crossTotal B m := by
  let X := realBlock B.b m false
  let Y := realBlock B.b m true
  have h : realBlocks B.b m = X ++ Y := List.map_append
  have he : vsum Y (fun y => vsum X (pair B y)) = vsum X (fun x => vsum Y (pair B x)) := by
    rw [sum_switch]
    apply congrArg (vsum X)
    funext x
    apply congrArg (vsum Y)
    funext y
    exact pairSymm B y x
  have ht : 2*energy B (X ++ Y) = 2*energy B X + 2*energy B Y + 2*crossTotal B m := by
    unfold energy
    simp only [twiceHalf,appendSum,sum_add]
    rw [he]
    have hc : crossTotal B m = vsum X (fun x => vsum Y (pair B x)) := rfl
    grind
  rw [h]
  change energy B (X ++ Y) = energy B X + energy B Y + _
  grind

def boundC (B : Bulk R) := faceCost B + (alpha B)^2 + 2*alpha B

theorem natCount (m : Nat) : (natR (2*(m*m)):R) = 2 * (natR m:R)^2 := by
  rw [natMul,natMul]
  have h2 : (natR 2:R) = 2 := by change (0:R)+1+1 = 2; grind
  grind

theorem twoBlockSurface (B : Bulk R) (hb : B.correct) (m : Nat) (hm : 0 < m) :
    let delta := energy B (realBlocks B.b m) - natR (2*(m*m))*eStar B
    (-(boundC B*natR m) ≤ delta ∧ delta ≤ boundC B*natR m) := by
  have hx := blockSurface B hb m false
  have hy := blockSurface B hb m true
  have hc := crossBound B hb m hm
  have he := combinedEnergy B m
  have h1 := alphaPositive B hb
  have ht := natGe (R := R) hm
  have h2 := OrderedRing.sq_nonneg (a := alpha B)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left ht h2
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left ht (Preorder.le_of_lt h1)
  rw [natCount]
  unfold boundC
  grind

end
end PlanarLJ.Grid
