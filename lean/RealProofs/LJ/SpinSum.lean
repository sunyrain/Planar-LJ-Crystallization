import LJ.Spin
/-! Reindexing the infinite exterior. No rotation invariance of a finite
coefficient box is assumed. Beyond a proved radius the extra summands are nonpositive. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


theorem negativeExtras {I : Type} (X Y : List I) (f : I → R) (hx : X.Nodup)
    (hy : Y.Nodup) (hs : ∀ y ∈ Y, y ∈ X) (hf : ∀ x ∈ X, x ∉ Y → f x ≤ 0) :
    vsum X f ≤ vsum Y f := by
  induction Y generalizing X with
  | nil =>
    have h := sumCompare X f (fun _ => 0) (fun x h => hf x h (by simp))
    rw [sum_zero] at h
    exact h
  | cons y Y ih =>
    obtain ⟨hn,hY⟩ := List.nodup_cons.mp hy
    obtain ⟨Z,hp⟩ : ∃ Z, X.Perm (y::Z) := by
      obtain ⟨U,V,h⟩ := List.mem_iff_append.mp (hs y List.mem_cons_self)
      rw [h]
      exact ⟨_,List.perm_middle⟩
    have hz : ∀ t ∈ Y, t ∈ Z := by
      intro t h
      have hh := hp.mem_iff.mp (hs t (List.mem_cons_of_mem _ h))
      rcases List.mem_cons.mp hh with rfl|h'
      · exact False.elim (hn h)
      · exact h'
    obtain ⟨hnz,hz'⟩ := List.nodup_cons.mp (hp.nodup_iff.mp hx)
    have h := ih Z hz' hY hz (by
      intro t ht hty
      apply hf t (hp.mem_iff.mpr (List.mem_cons_of_mem _ ht))
      intro he
      rcases List.mem_cons.mp he with rfl|h
      · exact hnz ht
      · exact hty h)
    rw [vsumPerm hp]
    change f y + vsum Z f ≤ f y + vsum Y f
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem finiteCutoff {b : R} (Y : Config R) (h : ∀ y ∈ Y, latticeMember b y) :
    ∃ m, ∀ k, m ≤ k → ∀ y ∈ Y, y ∈ latticeBox b k := by
  induction Y with
  | nil => exact ⟨0,by simp⟩
  | cons y Y ih =>
    obtain ⟨j,hj⟩ := h y List.mem_cons_self
    obtain ⟨i,hi⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨i+j,?_⟩
    intro k hk z hz
    rcases List.mem_cons.mp hz with rfl|h'
    · exact boxGrows b (by omega) hj
    · exact hi k (by omega) z h'

theorem spunWithin {b : R} (hb : 4*b*b = 3) (j : Nat) :
    ∃ m, ∀ k, m ≤ k → ∀ y ∈ (latticeBox b j).map (spin b), y ∈ latticeBox b k := by
  apply finiteCutoff
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact spinLattice hb ⟨j,hx⟩

theorem extraDistant {B : Bulk R} (hb : B.correct) {l : R} {j : Nat}
    (hj : 8*(l*l + alpha B + 1) ≤ (natR j:R)) {x y : P R} (hx : norm2 x ≤ l*l)
    (hy : latticeMember B.b y) (hmiss : y ∉ (latticeBox B.b j).map (spin B.b)) :
    alpha B + 1 ≤ d2 x y := by
  have h := hb.2.1
  have hn : (natR j:R)^2 ≤ 2*norm2 y := by
    apply Classical.byContradiction
    intro he
    apply hmiss
    obtain ⟨z,rfl⟩ := spinOnto h y
    apply List.mem_map_of_mem
    apply cutoffDisk h _ ((spinLatticeIff h z).mp hy)
    have hh : norm2 (spin B.b z) = norm2 z := spinDot h z z
    rw [hh] at he
    grind
  have ht := Window.triangleSq y x origin
  rw [distZero,distZero,distSymm y x] at ht
  have hp := OrderedRing.sq_nonneg (a := l)
  have ha := alphaPositive B hb
  have hm := OrderedRing.mul_nonneg (natNonneg (R := R) j) (by grind : 0 ≤ (natR j:R) - 1)
  grind

theorem spunOuterLe {B : Bulk R} (hb : B.correct) (ν : P R) {l : R} {j k : Nat}
    (hj : 8*(l*l + alpha B + 1) ≤ (natR j:R))
    (hsub : ∀ y ∈ (latticeBox B.b j).map (spin B.b), y ∈ latticeBox B.b k)
    {x : P R} (hx : norm2 x ≤ l*l) :
    outsideSum B (spin B.b ν) l (spin B.b x) k ≤ outsideSum B ν l x j := by
  let f := fun y => if dot y (spin B.b ν) < 0 ∧ ¬inSquare (spin B.b ν) l y
    then pair B (spin B.b x) y else 0
  have hh : outsideSum B ν l x j = vsum ((latticeBox B.b j).map (spin B.b)) f := by
    rw [sumMap,outsideSum]
    simp only [f,spinDot hb.2.1,spinSquare hb.2.1,spinPair hb]
  rw [hh]
  apply negativeExtras _ _ f (latticeNodup hb.1 k) (spinNodup hb.2.1 (latticeNodup hb.1 j)) hsub
  intro y hy hmiss
  have hd := extraDistant hb hj (x := spin B.b x)
    (by rw [norm2,spinDot hb.2.1]; exact hx) ⟨k,hy⟩ hmiss
  unfold f pair
  split
  · split
    · exact le_refl _
    · exact Preorder.le_of_lt (distantPair (alphaPositive B hb) hd)
  · exact le_refl _

theorem spunPartialLe {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν)
    {root : R → R} {l : R} {X : Config R} (hx : admissibleCell B root ν l X)
    {j k : Nat} (hj : 8*(l*l + alpha B + 1) ≤ (natR j:R))
    (hsub : ∀ y ∈ (latticeBox B.b j).map (spin B.b), y ∈ latticeBox B.b k) :
    cellPartial B (spin B.b ν) l (X.map (spin B.b)) k ≤ cellPartial B ν l X j := by
  simp only [cellPartial,sumMap,spinPair hb]
  apply sumCompare
  intro x h
  have hh := spunOuterLe hb ν hj hsub (squareRadius hu (hx.2.1 x h))
  let a := vsum X (pair B x)
  let p := outsideSum B (spin B.b ν) l (spin B.b x) k
  let q := outsideSum B ν l x j
  change (a+p)/2 - eStar B ≤ (a+q)/2 - eStar B
  have h1 := twiceHalf (a+p)
  have h2 := twiceHalf (a+q)
  grind

end
end PlanarLJ.Analysis
