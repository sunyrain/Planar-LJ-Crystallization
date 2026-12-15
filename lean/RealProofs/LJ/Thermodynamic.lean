import LJ.Binding

/-!
Thermodynamic limit and the exact relation between the first-order
lattice coefficient and a finite-configuration lower bound.
-/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem infExists {root : R → R} (hr : RealField R root)
    (S : R → Prop) (hn : ∃ x, S x) (hl : ∃ l, ∀ x, S x → l ≤ x) :
    ∃ z, realInf S z := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨l,hl⟩ := hl
  let T := fun y => ∀ w, S w → y ≤ w
  have h : ∀ y, T y → y ≤ x := fun y hy => hy x hx
  obtain ⟨z,hz,hu⟩ := hr.1 T ⟨l,hl⟩ ⟨x,h⟩
  refine ⟨z,fun w hw => hu w (fun y hy => hy w hw),?_⟩
  intro d hd
  apply Classical.byContradiction
  intro hn
  have h1 : T (z+d) := by
    intro w hw
    have h2 : ¬w < z+d := fun hlt => hn ⟨w,hw,hlt⟩
    grind
  have hh := hz _ h1
  grind

theorem infLower {S : R → Prop} {v l : R} (h : realInf S v)
    (hl : ∀ x, S x → l ≤ x) : l ≤ v := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨x,hx,h'⟩ := h.2 (l-v) (by grind)
  have := hl x hx
  grind

def ratios (F : Nat → R) (x : R) : Prop := ∃ n : Nat, 0 < n ∧ x = F n / natR n

def thermodynamic (F : Nat → R) (v : R) : Prop :=
  realInf (ratios F) v ∧ limit (fun n => F n / natR n) v

theorem natPos {n : Nat} (h : 0 < n) : 0 < (natR n:R) := by
  have hh := natGe (R := R) h
  grind

theorem lowerEquiv {F : Nat → R} {z v : R} (h : realInf (ratios F) v)
    (h0 : F 0 = 0) : z ≤ v ↔ ∀ n, natR n*z ≤ F n := by
  constructor
  · intro hz n
    by_cases hn : 0 < n
    · have hv := h.1 _ ⟨n,hn,rfl⟩
      have hp := natPos (R := R) hn
      have h1 := OrderedRing.mul_le_mul_of_nonneg_left (le_trans hz hv) (Preorder.le_of_lt hp)
      have h2 := divCancel (F n) _ hp
      grind
    · have he : n = 0 := by omega
      rw [he,h0]
      change (0:R)*z ≤ 0
      grind
  · intro hb
    apply infLower h
    rintro _ ⟨n,hn,rfl⟩
    have hp := natPos (R := R) hn
    apply posCancel hp
    rw [divCancel _ _ hp]
    exact hb n

theorem ratioInf {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} (hm : ∀ n, minimum B n (F n)) :
    ∃ v, realInf (ratios F) v := by
  apply infExists hr _ ⟨_,1,by decide,rfl⟩
  refine ⟨-45,?_⟩
  rintro _ ⟨n,hn,rfl⟩
  have hp := natPos (R := R) hn
  apply posCancel hp
  rw [divCancel _ _ hp]
  have hh := minLinear hr hb (hm n)
  grind

theorem largeNat {root : R → R} (hr : RealField R root) {d : R} (hd : 0 < d) (a : R) :
    ∃ N : Nat, 0 < N ∧ ∀ n, N ≤ n → a < natR n*d := by
  obtain ⟨k,hk⟩ := hr.2.1 (a/d)
  have h1 := OrderedRing.mul_lt_mul_of_pos_left hk hd
  have h2 := divCancel a _ hd
  refine ⟨k+1,by omega,?_⟩
  intro n hn
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right (natOrder (R := R) (by omega : k ≤ n))
    (Preorder.le_of_lt hd)
  grind

theorem finiteBlockComparison {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} (hm : ∀ n, minimum B n (F n))
    (m n : Nat) (h : 0 < m) :
    F n ≤ natR n*(F m/natR m) + 45*natR m := by
  let q := n / m
  let r := n % m
  let e := F m / natR m
  have h1 : q*m + r = n := by
    have hh := Nat.div_add_mod n m
    unfold q r
    rw [Nat.mul_comm]
    exact hh
  have h2 : r < m := Nat.mod_lt _ h
  have h3 := freeMono hb hm (by omega : q*m ≤ n)
  have h4 := repeated hb hm q m
  have h5 : natR m * e = F m := divCancel (F m) _ (natPos h)
  have h6 : -45 ≤ e := by
    apply posCancel (natPos (R := R) h)
    have hh := minLinear hr hb (hm m)
    grind
  have h7 := OrderedRing.mul_le_mul_of_nonneg_left h6 (natNonneg r)
  have h8 := natOrder (R := R) (Nat.le_of_lt h2)
  have h9 := congrArg (natR (K := R)) h1
  rw [natAdd,natMul] at h9
  have h10 := congrArg (fun y => y*e) h9
  have h11 := congrArg (fun y => natR q * y) h5
  change F n ≤ natR n*e + _
  grind

theorem thermodynamicLimit {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} (hm : ∀ n, minimum B n (F n)) :
    ∃ v, thermodynamic F v := by
  obtain ⟨v,hv⟩ := ratioInf hr hb hm
  refine ⟨v,hv,?_⟩
  intro d hd
  have hd' := Compact.halfPos hd
  obtain ⟨_,⟨m,hpm,rfl⟩,hclose⟩ := hv.2 _ hd'
  obtain ⟨N,hN,hlarge⟩ := largeNat hr hd' (45 * natR m)
  refine ⟨N,?_⟩
  intro n hn
  have hp : 0 < n := by omega
  have hl := hv.1 _ ⟨n,hp,rfl⟩
  have hu := finiteBlockComparison hr hb hm m n hpm
  have hh := hlarge n hn
  have hrn := natPos (R := R) hp
  have hu' := OrderedRing.mul_lt_mul_of_pos_left hclose hrn
  have hdiv := divCancel (F n) _ hrn
  have h2 := congrArg (fun z => natR n*z) (twiceHalf d)
  have h3 : F n / natR n < v+d := by
    apply Classical.byContradiction
    intro hbad
    have h4 := OrderedRing.mul_le_mul_of_nonneg_left
      (by grind : v+d ≤ F n / natR n) (Preorder.le_of_lt hrn)
    grind
  unfold close modR
  split <;> grind

theorem rootSquare {root : R → R} (hr : RealField R root) {t : R} (ht : 0 ≤ t) :
    root (t*t) = t := by
  obtain ⟨h1,h2⟩ := hr.2.2.1 _ (OrderedRing.mul_nonneg ht ht)
  by_cases h : root (t*t) = t
  · exact h
  · by_cases h' : t < root (t*t)
    · have := OrderedRing.mul_pos (by grind : 0 < root (t*t)-t) (by grind : 0 < root (t*t)+t)
      grind
    · have := OrderedRing.mul_pos (by grind : 0 < t-root (t*t)) (by grind : 0 < t+root (t*t))
      grind

theorem upperBulk {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} (hm : ∀ n, minimum B n (F n))
    {v : R} (hv : realInf (ratios F) v) : v ≤ eStar B := by
  have hl := (lowerEquiv hv (zeroEnergy (hm 0))).mp (le_refl v)
  apply Classical.byContradiction
  intro hbad
  have hd : 0 < v - eStar B := by grind
  obtain ⟨N,hN,h⟩ := largeNat hr hd (upperC B)
  have hh := OrderedRing.mul_lt_mul_of_pos_left (h N (Nat.le_refl _)) (natPos hN)
  have h1 := hl (N*N)
  have h2 := surfaceUpper hr hb hm (N*N)
  rw [natMul] at h1 h2
  rw [rootSquare hr (natNonneg N)] at h2
  grind

def sharpBulk (B : Bulk R) : Prop :=
  ∀ X : Config R, X.Nodup → natR X.length * eStar B ≤ energy B X

omit [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem finiteSharpIff {B : Bulk R} {F : Nat → R} (hm : ∀ n, minimum B n (F n)) :
    sharpBulk B ↔ ∀ n, natR n * eStar B ≤ F n := by
  constructor
  · intro h n
    obtain ⟨X,⟨hn,hl⟩,he⟩ := (hm n).1
    have hh := h X hn
    rw [hl,he] at hh
    exact hh
  · intro h X hx
    exact le_trans (h X.length) ((hm _).2 _ ⟨hx,rfl⟩)

theorem bulkIff {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} (hm : ∀ n, minimum B n (F n))
    {v : R} (hv : thermodynamic F v) : sharpBulk B ↔ v = eStar B := by
  have h1 := upperBulk hr hb hm hv.1
  rw [finiteSharpIff hm,← lowerEquiv hv.1 (zeroEnergy (hm 0))]
  grind

theorem rootPos {root : R → R} (hr : RealField R root) {s : R} (hs : 0 < s) :
    0 < root s := by
  obtain ⟨h1,h2⟩ := hr.2.2.1 s (Preorder.le_of_lt hs)
  have hh : root s ≠ 0 := by intro he; rw [he] at h2; grind
  grind

theorem rootLarge {root : R → R} (hr : RealField R root) (a : R) :
    ∃ N : Nat, ∀ n, N ≤ n → a < root (natR n) := by
  obtain ⟨N,hN⟩ := hr.2.1 (a*a)
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨hp,he⟩ := hr.2.2.1 _ (natNonneg n)
  have hh := natOrder (R := R) hn
  apply Classical.byContradiction
  intro hbad
  have hc := squareMono hp (by grind : root (natR n) ≤ a)
  grind

theorem collapse {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} (hm : ∀ n, minimum B n (F n))
    (hbad : ¬ sharpBulk B) (C : R) :
    Eventually (fun n => F n - natR n*eStar B < -C * root (natR n)) := by
  obtain ⟨v,hv⟩ := thermodynamicLimit hr hb hm
  have hu := upperBulk hr hb hm hv.1
  have hne := mt (bulkIff hr hb hm hv).mpr hbad
  let d := (eStar B - v)/2
  have hd : 0 < d := Compact.halfPos (by grind)
  have hh : 2*d = eStar B-v := twiceHalf _
  obtain ⟨N,hN⟩ := hv.2 d hd
  obtain ⟨M,hM⟩ := rootLarge hr (C/d)
  refine ⟨N+M+1,?_⟩
  intro n hn
  have hn' := natPos (R := R) (by omega : 0 < n)
  have hp := rootPos hr hn'
  have he := (hr.2.2.1 _ (natNonneg n)).2
  have h1 := close_upper (hN n (by omega))
  have h2 := OrderedRing.mul_lt_mul_of_pos_left (hM n (by omega)) hd
  have hc := divCancel C d hd
  have h3 := OrderedRing.mul_lt_mul_of_pos_left
    (by grind : C < d * root (natR n)) hp
  have h4 := OrderedRing.mul_lt_mul_of_pos_left
    (by grind : F n/natR n < eStar B - d) hn'
  have h5 := divCancel (F n) _ hn'
  have h6 := congrArg (fun z => z*d) he
  grind

/-- A one-sided bound at surface scale, even just along an unbounded
    sequence of particle numbers, would prove the sharp bulk bound for
    every finite configuration. -/
theorem surfaceTestIff {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} (hm : ∀ n, minimum B n (F n)) :
    sharpBulk B ↔ ∃ C : R, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧
      -C*root (natR n) ≤ F n - natR n*eStar B := by
  constructor
  · intro h
    refine ⟨0,fun N => ⟨N,Nat.le_refl _,?_⟩⟩
    have hh := (finiteSharpIff hm).mp h N
    grind
  · rintro ⟨C,h⟩
    apply Classical.byContradiction
    intro hh
    obtain ⟨N,hN⟩ := collapse hr hb hm hh C
    obtain ⟨n,hn,hv⟩ := h N
    have hc := hN n hn
    grind

theorem thermodynamicResult {root : R → R} (hr : RealField R root) :
    ∃ (B : Bulk R) (F : Nat → R) (v : R), B.correct ∧ (∀ n, minimum B n (F n)) ∧
      thermodynamic F v ∧ -45 ≤ v ∧ v ≤ eStar B ∧ (sharpBulk B ↔ v = eStar B) ∧
      (¬sharpBulk B → ∀ C : R, Eventually
        (fun n => F n - natR n * eStar B < -C * root (natR n))) := by
  obtain ⟨B,hb⟩ := bulkExists hr
  obtain ⟨F,hm⟩ := minimumSequence hr hb
  obtain ⟨v,hv⟩ := thermodynamicLimit hr hb hm
  have hl : -45 ≤ v := by
    apply (lowerEquiv hv.1 (zeroEnergy (hm 0))).mpr
    intro n
    have := minLinear hr hb (hm n)
    grind
  exact ⟨B,F,v,hb,hm,hv,hl,upperBulk hr hb hm hv.1,bulkIff hr hb hm hv,collapse hr hb hm⟩

end
end PlanarLJ.Analysis
