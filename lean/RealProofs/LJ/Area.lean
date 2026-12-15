import LJ.Interval

/-! Riemann area of an intersection of half-planes. A slice in either
direction is an interval. Summing the uniform mesh error in both directions
proves convergence even for a degenerate body. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def within (D x : R) := -D ≤ x ∧ x ≤ D

def confined (D : R) (p : R → R → Prop) : Prop :=
  ∀ x y, p x y → within D x ∧ within D y

def mask (p : R → R → Prop) (x y : R) : R := ind (p x y)

theorem oneAxisCompare {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 0 < n)
    {D d : R} (hD : 0 ≤ D) (hDk : D ≤ natR k) (hDm : D ≤ natR m) (hDn : D ≤ natR n)
    (hd : 0 < d) (hd' : d ≤ 1) (hdk : 1 ≤ natR k*d) (hdm : 1 ≤ natR m*d)
    (hdn : 1 ≤ natR n*d)
    (p : R → R → Prop) (hi : ∀ x, interval (p x)) (hb : confined D p) :
    avg n (fun x => avg k (mask p x)) ≤
      avg n (fun x => avg m (mask p x)) + 2*d*(2*D+1) := by
  have h : avg n (fun x => avg k (mask p x)) ≤
      avg n (fun x => avg m (mask p x) + 2*d*ind (within D x)) := by
    apply avgMono hn
    intro x _
    by_cases hx : within D x
    · have h1 := intervalCompare hk hm hDk hDm hd hdk hdm (p x) (hi x)
        (fun y hy => (hb x y hy).2)
      have h2 : (ind (within D x):R) = 1 := if_pos hx
      rw [h2]
      unfold mask
      grind
    · have he : mask p x = fun _ => 0 := by
        funext y
        exact if_neg (fun h => hx (hb x y h).1)
      have h0 : (ind (within D x):R) = 0 := if_neg hx
      rw [h0,he,avgZero hk,avgZero hm]
      grind
  rw [avgAdd,avgMul] at h
  have h1 := intervalAvg (by grind : -D ≤ D) hn (by grind) hDn hdn
  have h2 : avg n (fun x => (ind (within D x):R)) ≤ 2*D+1 := by
    unfold within
    dsimp only at h1
    grind
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left h2 (Preorder.le_of_lt hd)
  grind

theorem sliceHalfplane {u v a b x t : R} (ha : a*u+v ≤ t) (hb : b*u+v ≤ t)
    (h1 : a ≤ x) (h2 : x ≤ b) : x*u+v ≤ t := by
  by_cases h : 0 ≤ u
  · have := OrderedRing.mul_le_mul_of_nonneg_right h2 h
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_right h1 (by grind : 0 ≤ -u)
    grind

theorem vertical (c : P R → R) (x : R) : interval (fun y => wulff c (x,y)) := by
  intro a b y ha hb h1 h2 ν hu
  have h3 := ha ν hu
  have h4 := hb ν hu
  simp only [dot] at h3 h4 ⊢
  have h5 := sliceHalfplane (u := ν.2) (v := x*ν.1) (t := c ν) (by grind) (by grind) h1 h2
  grind

theorem horizontal (c : P R → R) (y : R) : interval (fun x => wulff c (x,y)) := by
  intro a b x ha hb h1 h2 ν hu
  exact sliceHalfplane (u := ν.1) (v := y*ν.2) (ha ν hu) (hb ν hu) h1 h2

theorem wulffConfined (c : P R → R) :
    ∃ D : R, 0 ≤ D ∧ confined D (fun x y => wulff c (x,y)) := by
  obtain ⟨r,hr⟩ := wulffBounded c
  let D := modR r+1
  have h := Compact.absBounds r
  have h0 : 0 ≤ D := by unfold D; grind
  have hd : r ≤ D*D := by
    have := OrderedRing.sq_nonneg (a := modR r)
    unfold D
    grind
  refine ⟨D,h0,?_⟩
  intro x y hw
  have h1 : x*x+y*y < r := hr (x,y) hw
  have h2 := OrderedRing.sq_nonneg (a := x)
  have h3 := OrderedRing.sq_nonneg (a := y)
  exact ⟨coordBound h0 (by grind),coordBound h0 (by grind)⟩

def areaGrid (c : P R → R) := quad (weighted (wulff c) (fun _ => 1))

theorem gridEq (c : P R → R) {n : Nat} (hn : 0 < n) :
    areaGrid c n = avg n (fun x => avg n (mask (fun u v => wulff c (u,v)) x)) := by
  rw [areaGrid,quadEq _ _ hn]
  rfl

theorem gridCompare (c : P R → R) {k m : Nat} (hk : 0 < k) (hm : 0 < m)
    {D d : R} (hD : 0 ≤ D) (hDk : D ≤ natR k) (hDm : D ≤ natR m)
    (hd : 0 < d) (hd' : d ≤ 1) (hdk : 1 ≤ natR k*d) (hdm : 1 ≤ natR m*d)
    (hb : confined D (fun x y => wulff c (x,y))) :
    areaGrid c k ≤ areaGrid c m + 4*d*(2*D+1) := by
  let p := fun x y => wulff c (x,y)
  let q := fun x y => p y x
  have hq : confined D q := fun x y h => (hb y x h).symm
  have h1 := oneAxisCompare hk hm hk hD hDk hDm hDk hd hd' hdk hdm hdk p (vertical c) hb
  have h2 := oneAxisCompare hk hm hm hD hDk hDm hDm hd hd' hdk hdm hdm q (horizontal c) hq
  have h3 : avg k (fun x => avg m (mask p x)) = avg m (fun y => avg k (mask q y)) :=
    avgComm k m (mask p)
  have h4 : avg m (fun x => avg m (mask p x)) = avg m (fun y => avg m (mask q y)) :=
    avgComm m m (mask p)
  rw [gridEq _ hk,gridEq _ hm]
  change avg k (fun x => avg k (mask p x)) ≤ avg m (fun x => avg m (mask p x)) + _
  grind

def CauchySeq (u : Nat → R) : Prop :=
  ∀ e : R, 0 < e → ∃ N : Nat, ∀ i j : Nat, N ≤ i → N ≤ j → u i ≤ u j+e

theorem cauchyComplete {root : R → R} (hr : RealField R root) {u : Nat → R}
    (h : CauchySeq u) : ∃ a, limit u a := by
  let S := fun x => Eventually (fun i => x ≤ u i)
  obtain ⟨N,hN⟩ := h 1 (by grind)
  have h1 : S (u N-1) := by
    refine ⟨N,?_⟩
    intro i hi
    have := hN N i (Nat.le_refl _) hi
    grind
  have h2 : ∀ x, S x → x ≤ u N+1 := by
    rintro x ⟨M,hM⟩
    have := hM (max M N) (Nat.le_max_left _ _)
    have := hN (max M N) N (Nat.le_max_right _ _) (Nat.le_refl _)
    grind
  obtain ⟨a,ha,ha'⟩ := hr.1 S ⟨_,h1⟩ ⟨_,h2⟩
  refine ⟨a,?_⟩
  intro e he
  obtain ⟨M,hM⟩ := h (e/2) (Compact.halfPos he)
  refine ⟨M,?_⟩
  intro i hi
  have h3 : S (u i-e/2) := by
    refine ⟨M,?_⟩
    intro j hj
    have := hM i j hi hj
    grind
  have h4 : ∀ x, S x → x ≤ u i+e/2 := by
    rintro x ⟨L,hL⟩
    have := hL (max L M) (Nat.le_max_left _ _)
    have := hM (max L M) i (Nat.le_max_right _ _) hi
    grind
  have := ha _ h3
  have := ha' _ h4
  have := twiceHalf e
  unfold close modR
  split <;> grind

theorem gridCauchy {root : R → R} (hr : RealField R root) (c : P R → R) :
    CauchySeq (areaGrid c) := by
  obtain ⟨D,hD,hb⟩ := wulffConfined c
  intro e he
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
  intro i j hi hj
  have hh := gridCompare c (by omega : 0 < i) (by omega : 0 < j)
    hD (h4 i (by omega)) (h4 j (by omega)) hd h2
    (Preorder.le_of_lt (hN' i (by omega))) (Preorder.le_of_lt (hN' j (by omega))) hb
  grind

theorem areaExists {root : R → R} (hr : RealField R root) (c : P R → R) :
    ∃ A, limit (quad (weighted (wulff c) (fun _ => 1))) A :=
  cauchyComplete hr (gridCauchy hr c)

theorem eventualLower {u : Nat → R} {a b : R} (ha : limit u a)
    (hb : Eventually (fun i => b ≤ u i)) : b ≤ a := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨N,hN⟩ := ha (b-a) (by grind)
  obtain ⟨M,hM⟩ := hb
  have := close_upper (hN (max N M) (Nat.le_max_left _ _))
  have := hM (max N M) (Nat.le_max_right _ _)
  grind

theorem areaUnique {c : P R → R} {A A' : R} (h : limit (areaGrid c) A)
    (h' : limit (areaGrid c) A') : A = A' := by
  have h1 := limitOrder h h' (fun _ => le_refl _)
  have h2 := limitOrder h' h (fun _ => le_refl _)
  grind

theorem areaNonneg {c : P R → R} {A : R} (h : limit (areaGrid c) A) : 0 ≤ A := by
  apply eventualLower h
  refine ⟨1,?_⟩
  intro n hn
  rw [gridEq c hn,← avgZero hn]
  apply avgMono hn
  intro x _
  exact avgNonneg hn (fun y => wulff c (x,y))

def InteriorBound (c : P R → R) : Prop :=
  ∃ t : R, 0 < t ∧ ∀ ν, unit ν → 2*t ≤ c ν

theorem innerBox {c : P R → R} {t : R} (ht : 0 < t) (h : ∀ ν, unit ν → 2*t ≤ c ν)
    {x y : R} (hx : within t x) (hy : within t y) : wulff c (x,y) := by
  intro ν hu
  have hh : ν.1*ν.1+ν.2*ν.2 = 1 := hu
  have := OrderedRing.sq_nonneg (a := ν.1)
  have := OrderedRing.sq_nonneg (a := ν.2)
  have h1 := coordBound (by grind : (0:R) ≤ 1) (a := ν.1) (by grind)
  have h2 := coordBound (by grind : (0:R) ≤ 1) (a := ν.2) (by grind)
  have aux : ∀ u v : R, within t u → (-1 ≤ v ∧ v ≤ 1) → u*v ≤ t := by
    intro u v h3 h4
    unfold within at h3
    by_cases hv : 0 ≤ v
    · have := OrderedRing.mul_le_mul_of_nonneg_right h3.2 hv
      have := OrderedRing.mul_le_mul_of_nonneg_left h4.2 (Preorder.le_of_lt ht)
      grind
    · have := OrderedRing.mul_le_mul_of_nonneg_right h3.1 (by grind : 0 ≤ -v)
      have := OrderedRing.mul_le_mul_of_nonneg_left h4.1 (Preorder.le_of_lt ht)
      grind
  have := aux _ _ hx h1
  have := aux _ _ hy h2
  have := h ν hu
  simp only [dot]
  grind

theorem avgRight (k : Nat) (a : R) (f : R → R) :
    avg k (fun x => f x * a) = avg k f * a := by
  have he : (fun x => f x * a) = (fun x => a*f x) := by funext x; grind
  rw [he,avgMul]
  grind

theorem areaLower {root : R → R} (hr : RealField R root) {c : P R → R} {A t : R}
    (h : limit (areaGrid c) A) (ht : 0 < t) (hc : ∀ ν, unit ν → 2*t ≤ c ν) :
    t*t ≤ A := by
  apply eventualLower h
  obtain ⟨N,hN,hN'⟩ := largeNat hr ht 1
  obtain ⟨M,hM⟩ := hr.2.1 t
  refine ⟨max N M,?_⟩
  intro k hk
  have hk0 : 0 < k := by omega
  have htk := le_trans (Preorder.le_of_lt hM) (natOrder (by omega : M ≤ k))
  let f := fun x => (ind (within t x):R)
  have hv : t ≤ avg k f := by
    have hh := intervalAvg (by grind : -t ≤ t) hk0 (by grind) htk
      (Preorder.le_of_lt (hN' k (by omega)))
    dsimp only at hh
    unfold f within
    grind
  have hlo := squareMono (Preorder.le_of_lt ht) hv
  rw [gridEq c hk0]
  have he : avg k (fun x => avg k (fun y => f x * f y)) = avg k f * avg k f := by
    simp only [avgMul,avgRight]
  apply le_trans (b := avg k (fun x => avg k (fun y => f x*f y))) (by rw [he]; grind)
  apply avgMono hk0
  intro x _
  apply avgMono hk0
  intro y _
  have h1 : within t x → within t y → wulff c (x,y) := innerBox ht hc
  unfold f mask ind
  split <;> split <;> split <;> grind

theorem areaPositive {root : R → R} (hr : RealField R root) {c : P R → R} {A : R}
    (h : limit (areaGrid c) A) (hc : InteriorBound c) : 0 < A := by
  obtain ⟨t,ht,hh⟩ := hc
  have := areaLower hr h ht hh
  have := OrderedRing.mul_pos ht ht
  grind

theorem surfaceCorrect {root : R → R} (hr : RealField R root) {B : Bulk R}
    {c : P R → R} (hc : CellLaw B root c) (hi : InteriorBound c) :
    ∃ A, (Surface.mk c A).correct B root := by
  obtain ⟨A,hA⟩ := areaExists hr c
  exact ⟨A,hc,areaPositive hr hA hi,wulffBounded c,hA⟩

end
end PlanarLJ.Analysis
