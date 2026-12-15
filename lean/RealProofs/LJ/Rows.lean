import LJ.Fibres
/-! Count successive occupied parallel lines. The last line uses the
transversal obtained by turning the displacement by sixty degrees. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem spinDet (b : R) (p : P R) : cross p (spin b p) = b*norm2 p := by
  simp only [cross,spin,norm2,dot]; grind

theorem rowCount {B : Bulk R} (hb : B.correct) {p ν : P R} (hp : Lattice B.b p)
    (hd : 0 < dot p ν) {X : Config R} (hn : X.Nodup)
    (hx : ∀ x ∈ X, starts B.b p ν x) {a u : R} (hau : a ≤ u)
    (ho : ∀ x ∈ X, a ≤ cross p x ∧ cross p x ≤ u) :
    B.b*natR X.length ≤ u-a+B.b*norm2 p := by
  have h0 : 0 < norm2 p := by
    have h := squarePos p origin (by intro h; rw [h,dotOrigin] at hd; grind)
    rwa [distZero] at h
  have h1 := OrderedRing.mul_pos hb.1 h0
  suffices h : ∀ k : Nat, ∀ Y : Config R, Y.length ≤ k → Y.Nodup →
      (∀ x ∈ Y, starts B.b p ν x) → ∀ v, v ≤ u →
      (∀ x ∈ Y, v ≤ cross p x ∧ cross p x ≤ u) →
      B.b*natR Y.length ≤ u-v+B.b*norm2 p from
    h X.length X (Nat.le_refl _) hn hx a hau ho
  intro k
  induction k with
  | zero =>
    intro Y hl _ _ v hv _
    rw [show Y.length = 0 by omega,show (natR 0:R) = 0 from rfl]; grind
  | succ k ih =>
    intro Y hl hy hsub v hv hh
    by_cases hemp : Y.length = 0
    · rw [hemp,show (natR 0:R) = 0 from rfl]; grind
    obtain ⟨z,hz⟩ := nonemptySites (by omega : 0 < Y.length)
    obtain ⟨x,hx,hmin⟩ := minMember Y (cross p) hz
    obtain ⟨A,C,hac,ha,hc⟩ := partition Y (fun y => cross p y = cross p x)
    obtain ⟨hnA,hnC,_⟩ := List.nodup_append.mp (hac.nodup hy)
    have hA : ∀ y ∈ A, y ∈ Y := fun y h => hac.mem_iff.mpr (List.mem_append.mpr (Or.inl h))
    have hC : ∀ y ∈ C, y ∈ Y := fun y h => hac.mem_iff.mpr (List.mem_append.mpr (Or.inr h))
    have hhA : ∀ y ∈ A, starts B.b p ν y := fun y h => hsub y (hA _ h)
    have hhC : ∀ y ∈ C, starts B.b p ν y := fun y h => hsub y (hC _ h)
    have hm : x ∈ A := (List.mem_append.mp (hac.mem_iff.mp hx)).resolve_right
      (fun h => hc x h rfl)
    have hlen := lengthPart hac
    have hax := hh x hx
    rw [hlen,natAdd]
    by_cases hc0 : C.length = 0
    · have hlat := spinLattice hb.2.1 (latticeToBox hp)
      obtain ⟨j,hj⟩ := hlat
      have bound := fibreCount hb.1 hp (boxLattice _ _ _ hj) hd (by rwa [spinDet]) hnA hhA ha
      rw [spinDet] at bound
      rw [hc0,show (natR 0:R) = 0 from rfl]; grind
    obtain ⟨w,hw⟩ := nonemptySites (by omega : 0 < C.length)
    obtain ⟨y,hy',hmin'⟩ := minMember C (cross p) hw
    have hh' := hh y (hC _ hy')
    have hl' : cross p x < cross p y := by
      have := hmin y (hC _ hy')
      have : cross p y ≠ cross p x := hc _ hy'
      grind
    have he : cross p (csub y x) = cross p y - cross p x := by simp only [cross,csub]; grind
    have hbound := fibreCount hb.1 hp
      (latticeDiff (hhC y hy').1 (hhA x hm).1) hd (by rw [he]; grind) hnA hhA ha
    rw [he] at hbound
    have hpa : 0 < A.length := List.length_pos_of_mem hm
    have hrest := ih C (by omega) hnC hhC (cross p y) hh'.2
      (fun z hz => ⟨hmin' z hz,(hh z (hC _ hz)).2⟩)
    grind

theorem detSpan {b l : R} {p x y ν : P R} (hu : unit ν) (hb : 4*b*b = 3)
    (hd : 0 < dot p ν) (hx : starts b p ν x) (hy : starts b p ν y)
    (hxx : inSquare ν l x) (hyy : inSquare ν l y) :
    cross p y - cross p x ≤ l*dot p ν + norm2 p := by
  have he : ∀ z, cross p z = dot p ν*cross ν z - cross ν p*dot z ν := by
    intro z
    have he := congrArg (fun r => r*cross p z) (show norm2 ν = 1 from hu)
    simp only [cross,norm2,dot] at *
    grind
  have hor := (orbitLengths (projectedOrbit hb p hu)).1
  have h1 : (dot p ν)^2+(cross ν p)^2 = norm2 p := by
    have he := congrArg (fun r => r*norm2 p) (show norm2 ν = 1 from hu)
    simp only [cross,norm2,dot] at he ⊢
    grind
  have h2 := hx.2; have h3 := hy.2
  have h4 := hxx.2; have h5 := hyy.2
  unfold inInterval at h4 h5
  have h6 := OrderedRing.mul_le_mul_of_nonneg_left
    (by grind : cross ν y - cross ν x ≤ l) (Preorder.le_of_lt hd)
  have h7 := OrderedRing.mul_nonneg (by grind : 0 ≤ dot p ν + (dot x ν-dot y ν))
    (by grind : 0 ≤ dot p ν - (dot x ν-dot y ν))
  have h8 := squareAlways (cross ν p-(dot x ν-dot y ν))
  have h9 := normNonnegative p
  rw [he y,he x]
  grind

theorem startCount {B : Bulk R} (hb : B.correct) {p ν : P R} (hp : Lattice B.b p)
    (hu : unit ν) {l : R} (hl : 0 < l) (hd : 0 < dot p ν)
    {X : Config R} (hn : X.Nodup)
    (hx : ∀ x ∈ X, starts B.b p ν x ∧ inSquare ν l x) :
    B.b*natR X.length ≤ l*dot p ν + 2*norm2 p := by
  have h1 := normNonnegative p
  have h2 := OrderedRing.mul_pos hl hd
  have h3 : B.b ≤ 1 := by
    have h4 := hb.2.1
    apply Classical.byContradiction; intro h
    have := squareMono (by grind : (0:R) ≤ 1) (by grind : 1 ≤ B.b)
    grind
  have h4 := OrderedRing.mul_le_mul_of_nonneg_right h3 h1
  by_cases h : X.length = 0
  · rw [h,show (natR 0:R) = 0 from rfl]; grind
  obtain ⟨y,hy⟩ := nonemptySites (by omega : 0 < X.length)
  obtain ⟨x,hx',hm⟩ := minMember X (cross p) hy
  have h5 := rowCount hb hp hd hn (fun z hz => (hx z hz).1)
    (by grind : cross p x ≤ cross p x + l*dot p ν + norm2 p) (by
      intro z hz
      have := detSpan hu hb.2.1 hd (hx x hx').1 (hx z hz).1 (hx x hx').2 (hx z hz).2
      exact ⟨hm z hz,by grind⟩)
  grind

end
end PlanarLJ.Analysis
