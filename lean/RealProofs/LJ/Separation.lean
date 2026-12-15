import LJ.LatticeMetric

/-!
Uniform short-distance exclusion by minimality and finite packing.
This branch does not use the sharper 0.82 claim in the manuscript.
-/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

omit [Field R] [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem minMember {I : Type} (X : List I) (f : I → R) {a : I} (ha : a ∈ X) :
    ∃ b ∈ X, ∀ c ∈ X, f b ≤ f c := by
  induction X generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases h : ∃ z, z ∈ xs
    · obtain ⟨z,hz⟩ := h
      obtain ⟨y,hy,hmin⟩ := ih hz
      cases le_total (a := f x) (b := f y) with
      | inl hl =>
        refine ⟨x,List.mem_cons_self,?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl|hm
        · exact le_refl _
        · exact le_trans hl (hmin _ hm)
      | inr hr =>
        refine ⟨y,List.mem_cons_of_mem _ hy,?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl|hm
        · exact hr
        · exact hmin _ hm
    · refine ⟨x,List.mem_cons_self,?_⟩
      intro c hc
      have he := (List.mem_cons.mp hc).resolve_right (fun hc' => h ⟨c,hc'⟩)
      rw [he]
      exact le_refl _

def distinctPairs (X : Config R) : List (P R × P R) :=
  (X.flatMap (fun x => X.map (fun y => (x,y)))).filter fun z => decide (z.1 ≠ z.2)

omit [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem memPairs {X : Config R} {x y : P R} :
    (x,y) ∈ distinctPairs X ↔ x ∈ X ∧ y ∈ X ∧ x ≠ y := by
  simp only [distinctPairs,List.mem_filter,decide_eq_true_eq,List.mem_flatMap,List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u,hu,v,hv,rfl,rfl⟩,hne⟩
    exact ⟨hu,hv,hne⟩
  · rintro ⟨hx,hy,hn⟩
    exact ⟨⟨x,hx,y,hy,rfl,rfl⟩,hn⟩

theorem closest {root : R → R} (hr : RealField R root) {X : Config R}
    (hn : X.Nodup) {x y : P R} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) :
    ∃ s : R, 0 < s ∧ Sep s X ∧ ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ d2 a b = s*s := by
  obtain ⟨⟨a,b⟩,hab,hmin⟩ := minMember (distinctPairs X) (fun p => d2 p.1 p.2)
    (memPairs.mpr ⟨hx,hy,hne⟩)
  obtain ⟨ha,hb,hn'⟩ := memPairs.mp hab
  have hp := squarePos a b hn'
  obtain ⟨hs,he⟩ := hr.2.2.1 _ (Preorder.le_of_lt hp)
  refine ⟨root (d2 a b),?_,⟨hn,?_⟩,a,ha,b,hb,hn',he.symm⟩
  · have hz : root (d2 a b) ≠ 0 := by intro hh; rw [hh] at he; grind
    grind
  · intro u hu v hv huv
    rw [he]
    exact hmin (u,v) (memPairs.mpr ⟨hu,hv,huv⟩)

theorem closestWeight (B : Bulk R) (hb : B.correct) {s : R} (hs : 0 < s)
    {X : Config R} (hx : Sep s X) {x y : P R} (hy : y ∈ X)
    (hne : x ≠ y) (he : d2 x y = s*s) :
    5*(coeff B x y)^2 - 34*coeff B x y - 180 ≤ 5*vsum X (pair B x) := by
  obtain ⟨Y,hY⟩ := permSite hy
  have hp : X.Perm ([y] ++ Y) := hY
  have sy := (sepPart hx hp).2.1
  have h1 := coeffPoly B x y hne
  rw [he] at h1
  have h2 : s^6*coeff B x y = alpha B := by grind
  have h3 := rowBound B hb x hs h2 Y sy
  rw [vsumPerm hY]
  change _ ≤ 5 * (pair B x y + vsum Y (pair B x))
  rw [pairCoeff]
  grind

theorem nearExclusion {B : Bulk R} (hb : B.correct) {s : R} (hs : 0 < s)
    {X : Config R} (hx : Sep s X) {x y : P R} (hy : y ∈ X)
    (hne : x ≠ y) (he : d2 x y = s*s) (hu : vsum X (pair B x) ≤ 0) :
    coeff B x y < 11 ∧ 1 < 11*s^6 ∧ 4 < 9*(s*s) := by
  have hw := closestWeight B hb hs hx hy hne he
  let A := coeff B x y
  have ha : A < 11 := by
    apply Classical.byContradiction
    intro ht
    have h := OrderedRing.mul_nonneg (by grind : 0 ≤ A-11) (by grind : 0 ≤ 5*A+21)
    unfold A at *
    grind
  have h1 := coeffPoly B x y hne
  rw [he] at h1
  have h2 := alphaOne hb
  have h3 := cubePos hs
  have h4 : 0 < s^6 := by have h := OrderedRing.mul_pos h3 h3; grind
  have h5 := OrderedRing.mul_lt_mul_of_pos_left ha h4
  have h6 : 1 < 11*s^6 := by unfold A at *; grind
  refine ⟨ha,h6,?_⟩
  apply Classical.byContradiction
  intro hn
  have hp := OrderedRing.mul_pos hs hs
  have hc := cubeMono (by grind : 0 ≤ 9*(s*s)) (by grind : 9*(s*s) ≤ 4)
  grind

theorem improvedGroundSep {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {n : Nat} {v : R}
    (hm : minimum B n v) {X : Config R} (hx : admissible n X) (he : energy B X = v)
    (x : P R) (hxx : x ∈ X) (y : P R) (hyy : y ∈ X) (hne : x ≠ y) :
    4 < 9*d2 x y ∧ 1 < 11*(d2 x y)^3 := by
  obtain ⟨s,hs,hsep,a,ha,b,hb',hab,he'⟩ := closest hr hx.1 hxx hyy hne
  have h := nearExclusion hb hs hsep hb' hab he' (siteNonpos B hb hm hx he a ha)
  have h1 := hsep.2 x hxx y hyy hne
  have h2 := cubeMono (OrderedRing.mul_nonneg (Preorder.le_of_lt hs) (Preorder.le_of_lt hs)) h1
  grind

theorem uniformRow {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {n : Nat} {v : R}
    (hm : minimum B n v) {X : Config R} (hx : admissible n X) (he : energy B X = v)
    (x : P R) (hxx : x ∈ X) : -89 ≤ vsum X (pair B x) := by
  by_cases ho : ∃ y ∈ X, x ≠ y
  · obtain ⟨y,hyy,hne⟩ := ho
    obtain ⟨s,hs,hsep,a,ha,b,hb',hab,he'⟩ := closest hr hx.1 hxx hyy hne
    have h := nearExclusion hb hs hsep hb' hab he' (siteNonpos B hb hm hx he a ha)
    have h1 := coeffPoly B a b hab
    rw [he'] at h1
    have h2 : s^6 * coeff B a b = alpha B := by grind
    have h3 := rowBound B hb x hs h2 X hsep
    grind
  · have h : vsum X (pair B x) = vsum X (fun _ => 0) := by
      apply vsumCongr
      intro y hy
      have he' : x = y := by
        apply Classical.byContradiction
        intro hn
        exact ho ⟨y,hy,hn⟩
      simp only [pair,if_pos he']
    rw [h,sum_zero]
    grind

theorem minLinear {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {n : Nat} {v : R}
    (hm : minimum B n v) : -45*natR n ≤ v := by
  obtain ⟨X,hx,he⟩ := hm.1
  have hh := sumLower (fun x => vsum X (pair B x)) (-89) X
    (uniformRow hr hb hm hx he)
  rw [hx.2] at hh
  have hz := natNonneg (R := R) n
  rw [← he,energy]
  have ht := twiceHalf (vsum X (fun x => vsum X (pair B x)))
  grind

theorem stability {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) (X : Config R) (hx : X.Nodup) :
    -45*natR X.length ≤ energy B X := by
  obtain ⟨v,hm⟩ := attained hr hb X.length
  exact le_trans (minLinear hr hb hm) (hm.2 _ ⟨hx,rfl⟩)

theorem oneStep {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} (hm : ∀ n, minimum B n (F n)) (n : Nat) :
    F n - 89 ≤ F (n+1) ∧ F (n+1) ≤ F n := by
  refine ⟨?_,freeMono hb hm (Nat.le_succ n)⟩
  obtain ⟨X,hX,hE⟩ := (hm (n+1)).1
  cases X with
  | nil => have hh := hX.2; simp at hh
  | cons x X =>
    have h := uniformRow hr hb (hm _) hX hE x List.mem_cons_self
    change -89 ≤ pair B x x + vsum X (pair B x) at h
    have hx : pair B x x = 0 := by simp [pair]
    have hl := hX.2
    rw [List.length_cons] at hl
    have h1 := (hm n).2 X ⟨(List.nodup_cons.mp hX.1).2,by omega⟩
    rw [addOne] at hE
    grind

end
end PlanarLJ.Analysis
