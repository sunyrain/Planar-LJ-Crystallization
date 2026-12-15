import LJ.LatticeBox

/-!
Finite-side surface cells: for every positive real side length and
every orientation, the admissible class is nonempty, the exterior
energy converges and the infimum is finite.
-/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def outer (ν : P R) (l : R) (y : P R) : Prop := dot y ν < 0 ∧ ¬inSquare ν l y
def outsideSum (B : Bulk R) (ν : P R) (l : R) (x : P R) (k : Nat) :=
  vsum (latticeBox B.b k) fun y => if dot y ν < 0 ∧ ¬inSquare ν l y then pair B x y else 0

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sumFiltered {I : Type} (X : List I) (f : I → R) (p : I → Prop) :
    vsum X (fun x => if p x then f x else 0) =
      vsum (X.filter fun x => decide (p x)) f := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
    change (if p x then f x else 0) + vsum xs (fun z => if p z then f z else 0) = _
    rw [ih]
    by_cases h : p x
    · rw [if_pos h,List.filter_cons_of_pos (p := fun z => decide (p z)) (decide_eq_true h)]
      rfl
    · rw [if_neg h,List.filter_cons_of_neg (p := fun z => decide (p z)) (by simp [h])]
      grind

theorem outsideLower {B : Bulk R} (hb : B.correct) (ν : P R) (l : R) (x : P R) (k : Nat) :
    -180 - 24*alpha B ≤ 5*outsideSum B ν l x k := by
  have hs := latticeSepBox hb.1 hb.2.1 k
  let q := fun y => decide (outer ν l y)
  have hy : Sep (1:R) ((latticeBox B.b k).filter q) := by
    refine ⟨List.Nodup.sublist List.filter_sublist hs.1,?_⟩
    intro a ha b hb' hn
    exact hs.2 a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb').1 hn
  have hh : outsideSum B ν l x k =
      vsum (latticeBox B.b k) (fun y => if outer ν l y then pair B x y else 0) := by
    apply vsumCongr
    intro y _
    by_cases h : outer ν l y
    · rw [if_pos h,if_pos (show dot y ν < 0 ∧ ¬inSquare ν l y from h)]
    · rw [if_neg h,if_neg (show ¬(dot y ν < 0 ∧ ¬inSquare ν l y) from h)]
  rw [hh,sumFiltered]
  exact rowBound B hb x (by grind : (0:R) < 1) (by grind : 1^6 * alpha B = alpha B) _ hy

theorem farLattice {B : Bulk R} (hb : B.correct) {l : R} {k : Nat}
    (hk : 8*(l*l+alpha B+1) ≤ natR (k+1)) {x y : P R} (hx : norm2 x ≤ l*l)
    (hy : y ∈ shell B.b k) :
    alpha B + 1 ≤ d2 x y := by
  have h1 := shellLower hb.2.1 k y hy
  have h2 := Window.triangleSq y x origin
  rw [distZero,distZero,distSymm y x] at h2
  have ht := geOne (R := R) k
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right ht (natNonneg (k+1))
  have hp := OrderedRing.sq_nonneg (a := l)
  have ha := alphaPositive B hb
  grind

theorem outsideStep {B : Bulk R} (hb : B.correct) (ν : P R) {l : R} {k : Nat}
    (hk : 8*(l*l+alpha B+1) ≤ natR (k+1)) {x : P R} (hx : norm2 x ≤ l*l) :
    outsideSum B ν l x (k+1) ≤ outsideSum B ν l x k := by
  let f := fun y => if dot y ν < 0 ∧ ¬inSquare ν l y then pair B x y else 0
  have h : vsum (shell B.b k) f ≤ vsum (shell B.b k) (fun _ => 0) := by
    apply sumCompare
    intro y hy
    have hd := farLattice hb hk hx hy
    unfold f pair
    split
    · split
      · exact le_refl _
      · exact Preorder.le_of_lt (distantPair (alphaPositive B hb) hd)
    · exact le_refl _
  rw [sum_zero] at h
  change vsum (latticeBox B.b (k+1)) f ≤ vsum (latticeBox B.b k) f
  rw [latticeBox,appendSum]
  grind

theorem cellStep {root : R → R} {B : Bulk R} (hb : B.correct)
    {ν : P R} (hu : unit ν) {l : R} {X : Config R} (hx : admissibleCell B root ν l X)
    {k : Nat} (hk : 8*(l*l+alpha B+1) ≤ natR (k+1)) :
    cellPartial B ν l X (k+1) ≤ cellPartial B ν l X k := by
  unfold cellPartial
  apply sumCompare
  intro x h
  have h1 := outsideStep hb ν hk (squareRadius hu (hx.2.1 x h))
  let a := vsum X (pair B x)
  change (a + outsideSum B ν l x (k+1))/2 - eStar B ≤ (a + outsideSum B ν l x k)/2 - eStar B
  have h2 := twiceHalf (a+outsideSum B ν l x (k+1))
  have h3 := twiceHalf (a+outsideSum B ν l x k)
  grind

theorem cellCard {root : R → R} {B : Bulk R} {ν : P R} (hu : unit ν)
    {l : R} (hl : 0 < l) (m : Nat) (hm : 0 < m) (hml : 2*l ≤ natR m)
    {X : Config R} (hx : admissibleCell B root ν l X) :
    X.length ≤ (3*m)*(3*m) := by
  let s := (1:R)/2
  have hh : 2*s = 1 := twiceHalf _
  have hsq := congrArg (fun z => z*z) hh
  have hs : Sep s X := by
    refine ⟨hx.1,?_⟩
    intro a ha b hb hn
    have hd := hx.2.2.2 a b (Or.inl ha) (Or.inl hb) hn
    grind
  apply countDisk (by grind : 0 < s) hs origin m hm
  intro x h
  rw [distSymm,distZero]
  have hr := squareRadius hu (hx.2.1 x h)
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right hml (by grind : 0 ≤ s)
  have h2 := congrArg (fun z => z*l) hh
  have h3 := squareMono (Preorder.le_of_lt hl) (by grind : l ≤ natR m * s)
  grind

def penalty (B : Bulk R) (m : Nat) : R := natR ((3*m)*(3*m)) + 180 + 24*alpha B

theorem cellLower {root : R → R} {B : Bulk R} (hb : B.correct)
    {ν : P R} {l : R} {X : Config R} (m : Nat) (hc : X.length ≤ (3*m)*(3*m))
    (_hx : admissibleCell B root ν l X) (k : Nat) :
    -natR ((3*m)*(3*m)) * penalty B m ≤ cellPartial B ν l X k := by
  have hp := alphaPositive B hb
  have hneg := negativeBulk hb
  have hn := natNonneg (R := R) ((3*m)*(3*m))
  have hlen := natOrder (R := R) hc
  have h0 : 0 ≤ penalty B m := by unfold penalty; grind
  have h := OrderedRing.mul_le_mul_of_nonneg_right hlen h0
  apply le_trans (b := natR X.length * (-penalty B m)) (by grind)
  unfold cellPartial
  apply sumLower
  intro x _
  have hi := energyRowRaw B x X
  have ho := outsideLower hb ν l x k
  have hh := twiceHalf (vsum X (pair B x) + outsideSum B ν l x k)
  change -penalty B m ≤ (vsum X (pair B x) + outsideSum B ν l x k)/2 - eStar B
  unfold penalty
  grind

theorem decreasingLimit {root : R → R} (hr : RealField R root) (f : Nat → R)
    (b : R) (hb : ∀ k, b ≤ f k) (N : Nat) (hm : ∀ k, N ≤ k → f (k+1) ≤ f k) :
    ∃ v, limit f v := by
  let S := fun z : R => ∃ k, N ≤ k ∧ z = f k
  have hl : ∀ z, S z → b ≤ z := by rintro _ ⟨k,_,rfl⟩; exact hb _
  obtain ⟨v,hv⟩ := infExists hr S ⟨_,N,Nat.le_refl _,rfl⟩ ⟨b,hl⟩
  refine ⟨v,?_⟩
  intro d hd
  obtain ⟨_,⟨k,hk,rfl⟩,hh⟩ := hv.2 d hd
  refine ⟨k,?_⟩
  intro n hn
  have hlow := hv.1 _ ⟨n,Nat.le_trans hk hn,rfl⟩
  have hhigh : f n ≤ f k := by
    clear hlow
    induction n with
    | zero => have he : k = 0 := by omega
              rw [he]; exact le_refl _
    | succ n ih =>
      by_cases h : k = n+1
      · rw [h]; exact le_refl _
      exact le_trans (hm n (by omega)) (ih (by omega))
  unfold close modR
  split <;> grind

theorem cellLimit {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {ν : P R} (hu : unit ν) {l : R} (hl : 0 < l) {X : Config R}
    (hx : admissibleCell B root ν l X) :
    ∃ v, limit (cellPartial B ν l X) v := by
  obtain ⟨m,hm⟩ := hr.2.1 (2*l)
  have hml : 2*l ≤ natR (m+1) := by rw [embedSucc]; grind
  obtain ⟨N,hN⟩ := hr.2.1 (8*(l*l+alpha B+1))
  have hc := cellCard hu hl _ (by omega) hml hx
  apply decreasingLimit hr _ _ (cellLower hb _ hc hx) N
  intro k hk
  exact cellStep hb hu hx (le_trans (Preorder.le_of_lt hN) (natOrder (by omega)))

theorem boundedLimit {f : Nat → R} {x y : R} (h : limit f x) (hb : ∀ k, y ≤ f k) : y ≤ x := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨k,hk⟩ := h (y-x) (by grind)
  have hh := close_upper (hk k (Nat.le_refl k))
  have := hb k
  grind

theorem finiteCell {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {ν : P R} (hu : unit ν) {l : R} (hl : 0 < l) : ∃ v, cellInf B root ν l v := by
  obtain ⟨m,hm⟩ := hr.2.1 (2*l)
  have hml : 2*l ≤ natR (m+1) := by rw [embedSucc]; grind
  obtain ⟨X,hX⟩ := referenceCell hr hb hu hl
  obtain ⟨z,hz⟩ := cellLimit hr hb hu hl hX
  let S := fun a => ∃ Y, admissibleCell B root ν l Y ∧ limit (cellPartial B ν l Y) a
  have hlow : ∀ a, S a → -natR ((3*(m+1))*(3*(m+1))) * penalty B (m+1) ≤ a := by
    rintro a ⟨Y,hY,ha⟩
    have hc := cellCard hu hl _ (by omega) hml hY
    exact boundedLimit ha (cellLower hb _ hc hY)
  obtain ⟨v,hv⟩ := infExists hr S ⟨z,X,hX,hz⟩ ⟨_,hlow⟩
  exact ⟨v,fun _ hx => cellLimit hr hb hu hl hx,hv⟩

end
end PlanarLJ.Analysis
