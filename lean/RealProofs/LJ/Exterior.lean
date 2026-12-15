import LJ.Strips

/-! Uniform control of the interaction with the fixed exterior.
Only the last two results in this file use the sharp bulk inequality. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem deepDist {ν : P R} (hu : unit ν) {l : R} {j : Nat}
    {x y : P R} (hx : Deep ν l l j x) (hy : ¬inSquare ν l y) :
    (natR j*(1:R))^2 ≤ d2 x y := by
  apply Classical.byContradiction
  intro hn
  have ht := natNonneg (R := R) j
  have h := projections (frame hu) ht (x := x) (y := y) (by grind)
  apply hy
  unfold Deep at hx
  unfold inSquare inInterval
  grind

theorem errMajor {j : Nat} (hj : 0 < j) {u : R}
    (h : 5*(natR j:R)^4*u ≤ 768) : u ≤ 4*err j := by
  have ht := natOrder (R := R) (show 1 ≤ j by omega)
  have hone : (natR 1:R) = 1 := by change (0:R)+1 = 1; grind
  rw [hone] at ht
  let t : R := natR j
  have ht' : 1 ≤ t := ht
  have hp : 0 < t := by grind
  have ha := OrderedRing.mul_le_mul_of_nonneg_right ht' (Preorder.le_of_lt hp)
  have hb := OrderedRing.mul_le_mul_of_nonneg_right (by grind : 1 ≤ t*t) (by grind : 0 ≤ t*t)
  have hc : (t+1)*(t+1+1) ≤ 6*t^4 := by grind
  have h1 : (t+1)*(t+1+1)*err j = (1536:R) := by
    rw [err,embedSucc (j+1),embedSucc j]
    exact divCancel 1536 _ (OrderedRing.mul_pos (by grind : 0 < t+1) (by grind : 0 < t+1+1))
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right hc (Preorder.le_of_lt (errPos (R := R) j))
  apply posCancel (show 0 < t^4 by grind)
  change 5*t^4*u ≤ 768 at h
  grind

theorem outsideErr {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν)
    {l : R} {x : P R} {j : Nat} (hx : Deep ν l l j x) (k : Nat) :
    -outsideSum B ν l x k ≤ 4*err j := by
  have ha := alphaTwo hb
  by_cases hj : j = 0
  · subst j
    have hh := outsideLower hb ν l x k
    have he : (err 0:R) = 1536/2 := by
      have h : (natR 1:R) * natR 2 = 2 := by change (0+1:R)*(0+1+1) = 2; grind
      rw [err,h]
    rw [he]
    have := twiceHalf (1536:R)
    grind
  let q := fun y => decide (outer ν l y)
  let Y := (latticeBox B.b k).filter q
  have hs := latticeSepBox hb.1 hb.2.1 k
  have hy : Sep (1:R) Y := by
    refine ⟨List.Nodup.sublist List.filter_sublist hs.1,?_⟩
    intro a aa b bb hn
    exact hs.2 a (List.mem_filter.mp aa).1 b (List.mem_filter.mp bb).1 hn
  have hd : ∀ y ∈ Y, (natR j*(1:R))^2 ≤ d2 x y := by
    intro y h
    have hh : outer ν l y := _root_.of_decide_eq_true (List.mem_filter.mp h).2
    exact deepDist hu hx hh.2
  have ht := tailEstimate B hb x (by grind : (0:R)<1) j (by omega) Y hy hd
  have hh : outsideSum B ν l x k = vsum Y (pair B x) := by
    unfold Y q
    rw [← sumFiltered]
    apply vsumCongr
    intro y _
    by_cases h : outer ν l y
    · rw [if_pos h,if_pos (show dot y ν < 0 ∧ ¬inSquare ν l y from h)]
    · rw [if_neg h,if_neg (show ¬(dot y ν < 0 ∧ ¬inSquare ν l y) from h)]
  have hl : vsum Y (fun y => -2*coeff B x y) ≤ vsum Y (pair B x) := by
    apply sumCompare
    intro y _
    rw [pairCoeff]
    have := OrderedRing.sq_nonneg (a := coeff B x y)
    grind
  rw [sum_mul] at hl
  have hp : 0 ≤ (natR j:R)^4 := by
    have := OrderedRing.sq_nonneg (a := (natR j:R)^2)
    grind
  have hv := OrderedRing.mul_le_mul_of_nonneg_left hl hp
  rw [hh]
  apply errMajor (by omega)
  grind

theorem exteriorLinear {root : R → R} (hr : RealField R root) {B : Bulk R}
    (hb : B.correct) {ν : P R} (hu : unit ν) {l : R} (hl : 1 ≤ l)
    {X : Config R} (hx : admissibleCell B root ν l X) (k : Nat) :
    vsum X (fun x => -outsideSum B ν l x k) ≤ 884736*l := by
  apply boundarySum hr hu hl (le_refl l) _ _ (cellSep hx) _
    (fun _ _ _ hd => outsideErr hb hu hd k)
  intro x h
  have hh := hx.2.1 x h
  have h0 : (natR 0:R) = 0 := rfl
  unfold inSquare inInterval at hh
  unfold Deep
  rw [h0]
  grind

theorem cellAccounting (B : Bulk R) (ν : P R) (l : R) (X : Config R) (k : Nat) :
    2*cellPartial B ν l X k + vsum X (fun x => -outsideSum B ν l x k) =
      2*(energy B X - natR X.length*eStar B) := by
  let f := fun x => vsum X (pair B x)
  let g := fun x => outsideSum B ν l x k
  have h := twiceHalf (vsum X f)
  have hh : vsum X (fun x => 2*((f x + g x)/2 - eStar B) + -g x) =
      vsum X (fun x => f x - 2*eStar B) := by
    apply vsumCongr
    intro x _
    have := twiceHalf (f x + g x)
    grind
  rw [sum_add,sum_mul,sumSub X f (fun _ => 2*eStar B),sumConst] at hh
  change 2*vsum X (fun x => (f x + g x)/2 - eStar B) + vsum X (fun x => -g x) =
    2*(vsum X f / 2 - natR X.length*eStar B)
  grind

theorem cellPartialLower {root : R → R} (hr : RealField R root) {B : Bulk R}
    (hb : B.correct) (hbulk : sharpBulk B) {ν : P R} (hu : unit ν) {l : R} (hl : 1 ≤ l)
    {X : Config R} (hx : admissibleCell B root ν l X) (k : Nat) :
    -442368*l ≤ cellPartial B ν l X k := by
  have h1 := cellAccounting B ν l X k
  have h2 := exteriorLinear hr hb hu hl hx k
  have h3 := hbulk X hx.1
  grind

theorem linearLower {root : R → R} (hr : RealField R root) {B : Bulk R}
    (hb : B.correct) (hbulk : sharpBulk B) {ν : P R} (hu : unit ν) {l v : R} (hl : 1 ≤ l)
    (hv : cellInf B root ν l v) : -442368*l ≤ v := by
  apply infLower hv.2
  rintro _ ⟨X,hx,h⟩
  exact boundedLimit h (cellPartialLower hr hb hbulk hu hl hx)

end
end PlanarLJ.Analysis
