import LJ.SiteTail

/-!
Integrality of the triangular lattice squared distance, and bounds
for the quotient of the two convergent lattice sums.
-/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem limitOrder {a b : Nat → R} {x y : R} (ha : limit a x)
    (hb : limit b y) (h : ∀ n, a n ≤ b n) : x ≤ y := by
  apply Classical.byContradiction
  intro hn
  have hd : 0 < (x-y)/2 := Compact.halfPos (by grind)
  obtain ⟨N,hN⟩ := ha _ hd
  obtain ⟨M,hM⟩ := hb _ hd
  have hu := close_lower (hN (max N M) (Nat.le_max_left _ _))
  have hv := close_upper (hM (max N M) (Nat.le_max_right _ _))
  have ht := twiceHalf (x-y)
  have hl := h (max N M)
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem axisInt (k : Nat) (x : R) (hx : x ∈ axis k) : ∃ i : Int, x = intR i := by
  have h0 : (natR 0:R) = 0 := rfl
  induction k with
  | zero =>
    rw [axis] at hx
    have h : x = 0 := List.mem_singleton.mp hx
    exact ⟨0,by rw [h]; change (0:R) = 0-0; grind⟩
  | succ k ih =>
    rw [axis] at hx
    rcases List.mem_cons.mp hx with rfl|ht
    · exact ⟨_,by rw [intVia (k+1) 0 rfl,h0]; grind⟩
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨_,by rw [intVia 0 (k+1) rfl,h0]; grind⟩
    · exact ih ht

def Lattice (b : R) (p : P R) := ∃ i j : Int, p = latticePoint b (intR i) (intR j)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem latticeOrigin (b : R) : Lattice b origin := by
  have hz : (intR 0:R) = 0 := by change (0:R)-0 = 0; grind
  refine ⟨0,0,?_⟩
  rw [hz]
  unfold latticePoint origin
  rw [Field.div_eq_mul_inv]
  apply Prod.ext <;> simp only <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem shellLattice (b : R) (k : Nat) {p : P R} (hp : p ∈ shell b k) : Lattice b p := by
  have hx1 := axisInt (k+1) (natR (k+1):R) (by rw [axis]; exact List.mem_cons_self)
  have hx2 := axisInt (k+1) (-natR (k+1):R) (by rw [axis]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have aux : ∀ a c : R, (∃ i, a = intR i) → (∃ j, c = intR j) → Lattice b (latticePoint b a c) := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ⟨i,j,rfl⟩
  simp only [shell,List.mem_append,List.mem_map] at hp
  rcases hp with (((⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩)
  · exact aux _ _ hx1 (axisInt _ _ hy)
  · exact aux _ _ hx2 (axisInt _ _ hy)
  · exact aux _ _ (axisInt _ _ hx) hx1
  · exact aux _ _ (axisInt _ _ hx) hx2

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem boxLattice (b : R) (k : Nat) (p : P R) (hp : p ∈ latticeBox b k) : Lattice b p := by
  induction k with
  | zero =>
    rw [latticeBox] at hp
    rw [List.mem_singleton.mp hp]
    exact latticeOrigin _
  | succ k ih =>
    rw [latticeBox] at hp
    exact (List.mem_append.mp hp).elim (fun h => shellLattice b k h) ih

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem latticeDiff {b : R} {x y : P R} (hx : Lattice b x) (hy : Lattice b y) :
    Lattice b (csub x y) := by
  obtain ⟨i,j,rfl⟩ := hx
  obtain ⟨k,l,rfl⟩ := hy
  refine ⟨i-k,j-l,?_⟩
  rw [intSub,intSub]
  unfold latticePoint csub
  simp only [Field.div_eq_mul_inv]
  apply Prod.ext <;> simp only <;> grind

theorem latticeInt {b : R} (hb : 4*b*b = 3) {x : P R} (hx : Lattice b x) :
    ∃ i : Int, norm2 x = intR i := by
  obtain ⟨i,j,rfl⟩ := hx
  exact ⟨i*i+i*j+j*j,by rw [triMetric hb]; simp only [intAdd,intMul]⟩

theorem latticeSep {b : R} (hb : 4*b*b = 3) {x y : P R}
    (hx : Lattice b x) (hy : Lattice b y) (hne : x ≠ y) :
    1 ≤ d2 x y := by
  have hp := squarePos x y hne
  obtain ⟨i,hi⟩ := latticeInt hb (latticeDiff hx hy)
  change d2 x y = intR i at hi
  have h0 : (intR 0:R) = 0 := by change (0:R)-0 = 0; grind
  have h1 : (intR 1:R) = 1 := by change (0:R)+1-0 = 1; grind
  by_cases h : 1 ≤ i
  · have hh := intSmallLe (R := R) h
    grind
  · have hh := intSmallLe (R := R) (by omega : i ≤ 0)
    grind

theorem latticeTerms {b : R} (hb : 4*b*b = 3) {x : P R} (hx : Lattice b x) :
    zterm 6 x ≤ zterm 3 x := by
  by_cases he : x = origin
  · rw [he,zterm,zterm,if_pos rfl,if_pos rfl]
    exact le_refl _
  have h := latticeSep hb hx (latticeOrigin _) he
  have hz : d2 x origin = norm2 x := by
    unfold d2 norm2 csub dot origin
    simp only
    grind
  rw [hz] at h
  have hp := cubeMono (by grind : (0:R) ≤ 1) h
  have hc : 0 < (norm2 x)^3 := by grind
  have h6 := OrderedRing.mul_pos hc hc
  have hc' : 0 < (norm2 x)^6 := by grind
  have hl := OrderedRing.mul_le_mul_of_nonneg_left hp (Preorder.le_of_lt hc)
  have hr := OrderedRing.mul_le_mul_of_nonneg_right
    (by grind : (norm2 x)^3 ≤ (norm2 x)^6) (Preorder.le_of_lt (invPositive hc))
  have h1 := divCancel 1 _ hc
  have h2 := divCancel 1 _ hc'
  simp only [zterm,if_neg he]
  apply posCancel hc'
  grind

theorem alphaOne {B : Bulk R} (hb : B.correct) : 1 ≤ alpha B := by
  have h : B.z12 ≤ B.z6 := limitOrder hb.2.2.2.2.2 hb.2.2.2.2.1
    (fun n => sumCompare _ _ _ (fun x hx => latticeTerms hb.2.1 (boxLattice B.b n x hx)))
  have h1 : B.z12 * alpha B = B.z6 := divCancel B.z6 _ hb.2.2.2.1
  apply posCancel hb.2.2.2.1
  grind

end
end PlanarLJ.Analysis
