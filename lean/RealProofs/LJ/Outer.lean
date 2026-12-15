import LJ.Disk
/-! A finite family of the actual defining half-planes with area
arbitrarily close to the Wulff area. Pick one violated constraint per
exterior grid point, and use the uniform grid estimate for convex slices. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


def halfPlanes (c : P R → R) (L : List (P R)) (x : P R) : Prop :=
  ∀ ν ∈ L, unit ν → dot x ν ≤ c ν

def FiniteOuter (c g : P R → R) : Prop :=
  ∃ L, ∀ x, wulff g x ↔ halfPlanes c L x

def corners (R : Type) [Field R] : List (P R) := [(1,0),(-1,0),(0,1),(0,-1)]

theorem axisConfined (c : P R → R) :
    ∃ D : R, 0 < D ∧ confined D (fun x y => halfPlanes c (corners R) (x,y)) := by
  let D := modR (c (1,0)) + modR (c (-1,0)) + modR (c (0,1)) + modR (c (0,-1)) + 1
  have h1 := Compact.absBounds (c (1,0))
  have h2 := Compact.absBounds (c (-1,0))
  have h3 := Compact.absBounds (c (0,1))
  have h4 := Compact.absBounds (c (0,-1))
  refine ⟨D,by unfold D; grind,?_⟩
  intro x y h
  have hx := h (1,0) (by simp [corners]) (by simp only [unit,norm2,dot]; grind)
  have hx' := h (-1,0) (by simp [corners]) (by simp only [unit,norm2,dot]; grind)
  have hy := h (0,1) (by simp [corners]) (by simp only [unit,norm2,dot]; grind)
  have hy' := h (0,-1) (by simp [corners]) (by simp only [unit,norm2,dot]; grind)
  simp only [dot] at hx hx' hy hy'
  unfold within D; grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem gridViolations (c : P R → R) (X : Config R) :
    ∃ L : Config R, ∀ x ∈ X, halfPlanes c L x → wulff c x := by
  have h : ∀ x : P R, ∃ ν : P R, (unit ν → dot x ν ≤ c ν) → wulff c x := by
    intro x
    by_cases h : wulff c x
    · exact ⟨origin,fun _ => h⟩
    apply Classical.byContradiction; intro hn
    exact h (fun ν hu => by
      apply Classical.byContradiction; intro he
      exact hn ⟨ν,fun a => (he (a hu)).elim⟩)
  let f := fun x => Classical.choose (h x)
  refine ⟨X.map f,?_⟩
  intro x hx hl
  exact Classical.choose_spec (h x) (hl (f x) (List.mem_map_of_mem hx))

theorem outerAtGrid {c : P R → R} {D : R} (hd : 0 < D)
    (hc : confined D (fun x y => halfPlanes c (corners R) (x,y))) {k : Nat} (hk : 0 < k) :
    ∃ g, FiniteOuter c g ∧ confined D (fun x y => wulff g (x,y)) ∧
      (∀ x, wulff c x → wulff g x) ∧ areaGrid g k ≤ areaGrid c k := by
  let X := (pts (R := R) k).flatMap (fun x => (pts (R := R) k).map (fun y => (x,y)))
  obtain ⟨M,hm⟩ := gridViolations c X
  let L := corners R ++ M
  let g := fun ν => if ν ∈ L then c ν else 2*D
  have hbox : ∀ x y, halfPlanes c L (x,y) → within D x ∧ within D y := by
    intro x y h
    exact hc _ _ (fun ν hν => h ν (List.mem_append.mpr (Or.inl hν)))
  have he : ∀ x, wulff g x ↔ halfPlanes c L x := by
    rintro ⟨x,y⟩
    constructor
    · intro h ν hv hu
      have := h ν hu
      simpa only [g,if_pos hv] using this
    · intro h ν hu
      unfold g
      split
      · next hv => exact h ν hv hu
      · obtain ⟨hx,hy⟩ := hbox x y h
        exact innerBox (c := fun _ => 2*D) hd (fun _ _ => le_refl _) hx hy ν hu
  refine ⟨g,⟨L,he⟩,fun x y h => hbox x y ((he _).mp h),
    fun x h => (he x).mpr (fun ν _ hu => h _ hu),?_⟩
  rw [gridEq _ hk,gridEq _ hk]
  apply avgMono hk
  intro x hx
  apply avgMono hk
  intro y hy
  apply indMono
  intro h
  exact hm (x,y) (List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem hy⟩)
    (fun ν hν => (he (x,y)).mp h ν (List.mem_append.mpr (Or.inr hν)))

theorem commonGrid {root : R → R} (hr : RealField R root) {D : R} (hD : 0 ≤ D)
    {e : R} (he : 0 < e) :
    ∃ N : Nat, ∀ c, confined D (fun x y => wulff c (x,y)) →
      ∀ i j : Nat, N ≤ i → N ≤ j → areaGrid c i ≤ areaGrid c j+e := by
  let a := 4*(2*D+1)+e
  let d := e/a
  have ha : 0 < a := by unfold a; grind
  have h1 : a*d = e := divCancel e a ha
  have hd : 0 < d := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : d ≤ 0) (Preorder.le_of_lt ha)
    grind
  have h2 : d ≤ 1 := by apply posCancel ha; unfold a at *; grind
  have h3 : 4*d*(2*D+1) ≤ e := by
    have := OrderedRing.mul_pos he hd
    unfold a at h1
    grind
  obtain ⟨N,hN,hN'⟩ := largeNat hr hd 1
  obtain ⟨M,hM⟩ := hr.2.1 D
  have h4 : ∀ i : Nat, M ≤ i → D ≤ natR i := fun i hi =>
    le_trans (Preorder.le_of_lt hM) (natOrder hi)
  refine ⟨max N M,?_⟩
  intro c hb i j hi hj
  have hh := gridCompare c (by omega : 0 < i) (by omega : 0 < j)
    hD (h4 i (by omega)) (h4 j (by omega)) hd h2
    (Preorder.le_of_lt (hN' i (by omega))) (Preorder.le_of_lt (hN' j (by omega))) hb
  grind


theorem outerArea {root : R → R} (hr : RealField R root) {c : P R → R} {A : R}
    (hc : limit (areaGrid c) A) {e : R} (he : 0 < e) :
    ∃ g V, FiniteOuter c g ∧ limit (areaGrid g) V ∧ A ≤ V ∧ V ≤ A+e := by
  obtain ⟨D,hD,hb⟩ := axisConfined c
  have h0 := positiveRatio he (by grind : (0:R) < 3)
  obtain ⟨N,hN⟩ := commonGrid hr (Preorder.le_of_lt hD) h0
  obtain ⟨j,hj⟩ := hc _ h0
  let k := N+j+1
  obtain ⟨g,hg,hg',hsub,hle⟩ := outerAtGrid hD hb (by unfold k; omega : 0 < k)
  obtain ⟨V,hV⟩ := areaExists hr g
  change limit (areaGrid g) V at hV
  refine ⟨g,V,hg,hV,?_,?_⟩
  · apply limitOrder hc hV
    intro n
    by_cases hn : 0 < n
    · rw [gridEq _ hn,gridEq _ hn]
      apply avgMono hn; intro x _
      apply avgMono hn; intro y _
      exact indMono (hsub (x,y))
    · rw [show n = 0 by omega]
      change (0:R)/(natR 0*natR 0) ≤ 0/(natR 0*natR 0)
      exact le_refl _
  · obtain ⟨i,hi⟩ := hV _ h0
    have h1 := close_lower (hi (i+N) (by omega))
    have h2 := close_upper (hj k (by unfold k; omega))
    have h3 := hN g hg' (i+N) k (by omega) (by unfold k; omega)
    have := divCancel e 3 (by grind)
    grind

end
end PlanarLJ.Analysis
