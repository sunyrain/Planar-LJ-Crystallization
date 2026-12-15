import LJ.Atoms
import LJ.Localization

/-!
An elementary convergence proof in the very same square exhaustion as Zsum.
Shell k+1 has 8(k+1) entries. For t=k+1 and a point with squared norm s
on that shell, 2s ≥ t² ≥ 1. For q = 3,6 its term is bounded by
128/(t²(t+1)), giving a telescoping bound for the sum.
-/
namespace PlanarLJ.Model
open Std Lean.Grind Classical
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem geOne (k : Nat) : 1 ≤ (natR (k+1):R) := Window.embedGeOne k

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem axisLength (k : Nat) : (axis (R := R) k).length = 2*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [axis,List.length_cons,ih]; omega

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem shellLength (b : R) (k : Nat) : (shell b k).length = 8*(k+1) := by
  simp only [shell,List.length_append,List.length_map,axisLength]
  omega

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem embedEight (k : Nat) : (natR (8*k):R) = 8 * natR k := by
  induction k with
  | zero =>
    change (0:R) = 8 * 0
    grind
  | succ k ih =>
    rw [Nat.mul_succ]
    simp only [embedSucc,ih]
    grind

theorem triMetric {b : R} (hb : 4*b*b = 3) (x y : R) :
    norm2 (latticePoint b x y) = x*x+x*y+y*y := by
  have h := twiceHalf y
  unfold norm2 dot latticePoint
  simp only
  have he := congrArg (fun z => z * y * y) hb
  have he' := congrArg (fun z => z * z) h
  have he'' := congrArg (fun z => z * x) h
  grind

theorem triLower {b : R} (hb : 4*b*b = 3) (x y : R) :
    x*x + y*y ≤ 2 * norm2 (latticePoint b x y) := by
  rw [triMetric hb]
  have hs : 0 ≤ (x+y)^2 := OrderedRing.sq_nonneg
  grind

theorem shellLower {b : R} (hb : 4*b*b = 3) (k : Nat) (p : P R)
    (hp : p ∈ shell b k) :
    (natR (k+1):R) * natR (k+1) ≤ 2 * norm2 p := by
  let t : R := natR (k+1)
  simp only [shell,List.mem_append,List.mem_map] at hp
  rcases hp with (((⟨y,_,rfl⟩|⟨y,_,rfl⟩)|⟨x,_,rfl⟩)|⟨x,_,rfl⟩)
  · have h := triLower hb t y
    have hs : 0 ≤ y^2 := OrderedRing.sq_nonneg
    grind
  · have h := triLower hb (-t) y
    have hs : 0 ≤ y^2 := OrderedRing.sq_nonneg
    grind
  · have h := triLower hb x t
    have hs : 0 ≤ x^2 := OrderedRing.sq_nonneg
    grind
  · have h := triLower hb x (-t)
    have hs : 0 ≤ x^2 := OrderedRing.sq_nonneg
    grind

theorem posCancel {x a c : R} (hx : 0 < x) (h : x*a ≤ x*c) : a ≤ c := by
  apply Classical.byContradiction
  intro hn
  have hp := OrderedRing.mul_pos hx (by grind : 0 < a-c)
  grind

theorem divCancel (x y : R) (hy : 0 < y) : y*(x/y) = x := by
  rw [Field.div_eq_mul_inv]
  have hi := Field.mul_inv_cancel (by grind : y ≠ 0)
  grind

theorem invPositive {s : R} (hs : 0 < s) : 0 < 1/s := by
  have h := divCancel 1 s hs
  apply Classical.byContradiction
  intro hn
  have hl := OrderedRing.mul_le_mul_of_nonneg_left (by grind : 1/s ≤ 0) (Preorder.le_of_lt hs)
  grind

theorem cubeMono {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) : a^3 ≤ b^3 := by
  have hb : 0 ≤ b := by grind
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right hab (OrderedRing.mul_nonneg ha ha)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right hab (OrderedRing.mul_nonneg ha hb)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right hab (OrderedRing.mul_nonneg hb hb)
  grind

theorem denominatorLower {t s : R} (ht : 1 ≤ t) (hs : t*t ≤ 2*s)
    {q : Nat} (hq : q = 3 ∨ q = 6) :
    0 < s ∧ 0 < s^q ∧ t*t*(t+1) ≤ 128 * s^q := by
  have ht0 : 0 ≤ t := by grind
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right ht ht0
  have hs0 : 0 < s := by grind
  have h3 := cubeMono ht0 (by grind : t ≤ 2*s)
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left ht (OrderedRing.mul_nonneg ht0 ht0)
  have h5 := OrderedRing.mul_pos (OrderedRing.mul_pos hs0 hs0) hs0
  have h6 := cubeMono (by grind : (0:R) ≤ 1) (by grind : 1 ≤ 2*s)
  have h7 := OrderedRing.mul_le_mul_of_nonneg_right h6 (by grind : 0 ≤ s^3)
  rcases hq with rfl|rfl <;> grind

theorem shellEstimate {b : R} (hb : 4*b*b = 3) (k : Nat) (p : P R) (hp : p ∈ shell b k)
    {q : Nat} (hq : q = 3 ∨ q = 6) :
    0 < zterm q p ∧
    (natR (k+1):R) * natR (k+1) * (natR (k+1)+1) * zterm q p ≤ 128 := by
  obtain ⟨hs,hpow,hbound⟩ := denominatorLower (geOne k) (shellLower hb k p hp) hq
  have hne : p ≠ origin := by
    intro he
    rw [he] at hs
    change 0 < (0:R)*0 + 0*0 at hs
    grind
  rw [zterm,if_neg hne]
  have hi := invPositive hpow
  have hh := OrderedRing.mul_le_mul_of_nonneg_right hbound (Preorder.le_of_lt hi)
  have hc := divCancel 1 _ hpow
  exact ⟨hi, by grind⟩

theorem appendSum {I : Type} (X Y : List I) (f : I → R) :
    vsum (X ++ Y) f = vsum X f + vsum Y f := by
  induction X with
  | nil =>
    change vsum Y f = 0 + vsum Y f
    grind
  | cons x xs ih =>
    change f x + vsum (xs ++ Y) f = (f x + vsum xs f) + vsum Y f
    grind

theorem positiveSum {I : Type} (X : List I) (f : I → R) (hn : X.length ≠ 0)
    (h : ∀ x ∈ X, 0 < f x) : 0 < vsum X f := by
  cases X with
  | nil => exact False.elim (hn rfl)
  | cons x xs =>
    have hh := h x List.mem_cons_self
    have ht := sumLower f 0 xs
      (fun y hy => Preorder.le_of_lt (h y (List.mem_cons_of_mem x hy)))
    change 0 < f x + vsum xs f
    grind

theorem sumUpperScaled {I : Type} (X : List I) (f : I → R) (a c : R)
    (h : ∀ x ∈ X, a * f x ≤ c) : a * vsum X f ≤ c * natR X.length := by
  induction X with
  | nil =>
    change a * 0 ≤ c * 0
    grind
  | cons x xs ih =>
    have hh := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    change a * (f x + vsum xs f) ≤ c * natR (xs.length+1)
    rw [embedSucc]
    grind

theorem telescopeStep {t a : R} (ht : 0 < t)
    (h : t*t*(t+1)*a ≤ 128 * (8*t)) :
    a ≤ 1024/t - 1024/(t+1) := by
  have h1 := divCancel 1024 t ht
  have ht1 : 0 < t+1 := by grind
  have h2 := divCancel 1024 (t+1) ht1
  apply posCancel (OrderedRing.mul_pos ht ht1)
  have h3 : t*(t+1)*a ≤ 1024 := by
    apply posCancel ht
    grind
  have h4 := congrArg (fun z => (t+1)*z) h1
  have h5 := congrArg (fun z => t*z) h2
  grind

theorem Zstep {b : R} (hb : 4*b*b = 3) {q : Nat} (hq : q = 3 ∨ q = 6) (k : Nat) :
    Zsum b q k < Zsum b q (k+1) ∧
    Zsum b q (k+1) ≤ Zsum b q k + 1024/(natR (k+1)) - 1024/(natR (k+2)) := by
  have hx := positiveSum (shell b k) (zterm q) (by rw [shellLength]; omega)
    (fun p hp => (shellEstimate hb k p hp hq).1)
  have hu := sumUpperScaled (shell b k) (zterm q) (natR (k+1)*natR (k+1)*(natR (k+1)+1))
    128 (fun p hp => (shellEstimate hb k p hp hq).2)
  rw [shellLength,embedEight] at hu
  have ht := geOne (R := R) k
  have hs := telescopeStep (by grind : 0 < (natR (k+1):R)) hu
  have he : Zsum b q (k+1) = vsum (shell b k) (zterm q) + Zsum b q k := by
    unfold Zsum
    rw [latticeBox,appendSum]
  rw [he,embedSucc (k+1)]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Zzero (b : R) (q : Nat) : Zsum b q 0 = 0 := by
  unfold Zsum vsum
  simp only [latticeBox,List.foldr_cons,List.foldr_nil,zterm]
  grind

theorem Zbounded {b : R} (hb : 4*b*b = 3) {q : Nat} (hq : q = 3 ∨ q = 6) (k : Nat) :
    Zsum b q k ≤ 1024 := by
  have h : Zsum b q k + 1024/natR (k+1) ≤ 1024 := by
    induction k with
    | zero =>
      rw [Zzero]
      have h1 : (natR 1:R) = 1 := by
        change (0:R)+1 = 1
        grind
      have hi := divCancel 1024 (1:R) (by grind)
      grind
    | succ k ih =>
      have hu := (Zstep hb hq k).2
      grind
  have h1 := geOne (R := R) k
  have hi := divCancel 1024 (natR (k+1):R) (by grind)
  have hp : 0 ≤ 1024/(natR (k+1):R) := by
    apply posCancel (by grind : 0 < (natR (k+1):R))
    grind
  grind

theorem increasingLimit {root : R → R} (hr : RealField R root)
    {f : Nat → R} (h0 : f 0 = 0) (hs : ∀ k, f k < f (k+1))
    (hbound : ∀ k, f k ≤ 1024) : ∃ z : R, 0 < z ∧ limit f z := by
  let S := fun x : R => ∃ k, f k = x
  have hub : ∀ x, S x → x ≤ 1024 := by
    rintro _ ⟨k,rfl⟩
    exact hbound k
  obtain ⟨z,hu,hl⟩ := hr.1 S ⟨_,0,rfl⟩ ⟨1024,hub⟩
  have hfu : ∀ k, f k ≤ z := fun k => hu _ ⟨k,rfl⟩
  have hz := hfu 1
  have h1 := hs 0
  refine ⟨z,by grind,?_⟩
  intro d hd
  have hnear : ∃ k, z-d < f k := by
    apply Classical.byContradiction
    intro hn
    have hle : ∀ x, S x → x ≤ z-d := by
      rintro _ ⟨k,rfl⟩
      have hnk : ¬z-d < f k := fun h => hn ⟨k,h⟩
      grind
    have hbad := hl _ hle
    grind
  obtain ⟨k,hk⟩ := hnear
  refine ⟨k,?_⟩
  intro n hn
  have hn' : z-d < f n := by
    induction n with
    | zero =>
      have h : k = 0 := by omega
      exact h ▸ hk
    | succ n ih =>
      by_cases he : k = n+1
      · exact he ▸ hk
      · exact Preorder.lt_trans (ih (by omega)) (hs n)
  have hv := hfu n
  unfold close modR
  split <;> grind

theorem Zconverges {root : R → R} (hr : RealField R root)
    {b : R} (hb : 4*b*b = 3) {q : Nat} (hq : q = 3 ∨ q = 6) :
    ∃ z : R, 0 < z ∧ limit (Zsum b q) z :=
  increasingLimit hr (Zzero b q) (fun k => (Zstep hb hq k).1) (Zbounded hb hq)

/-- No assumed summability, no numerical approximation of the infinite sums. -/
theorem bulkExists {root : R → R} (hr : RealField R root) : ∃ B : Bulk R, B.correct := by
  let b := root 3 / 2
  obtain ⟨h0,he⟩ := hr.2.2.1 3 (by grind)
  have hhalf : 2*b = root 3 := twiceHalf _
  have hb : 4*b*b = 3 := by
    have hh := congrArg (fun z => z*z) hhalf
    grind
  have hpos : 0 < b := by
    have hn : b ≠ 0 := by intro h; rw [h] at hb; grind
    grind
  obtain ⟨u,hu,lu⟩ := Zconverges hr hb (q := 3) (Or.inl rfl)
  obtain ⟨v,hv,lv⟩ := Zconverges hr hb (q := 6) (Or.inr rfl)
  exact ⟨⟨b,u,v⟩,hpos,hb,hu,hv,lu,lv⟩

end
end PlanarLJ.Model
