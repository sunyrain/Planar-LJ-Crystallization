import LJ.Separation

/-!
Joining finite clusters without a cutoff. The cross-term is strictly
negative for nonempty clusters after a suitable translation.
-/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def shiftX (t : R) (p : P R) : P R := (p.1+t,p.2)

theorem shiftedEnergy (B : Bulk R) (Y : Config R) (t : R) :
    energy B (Y.map (shiftX t)) = energy B Y := by
  have hp : ∀ x y, pair B (shiftX t x) (shiftX t y) = pair B x y := by
    intro x y
    have h1 : d2 (shiftX t x) (shiftX t y) = d2 x y := by
      unfold shiftX d2 norm2 csub dot
      simp only
      grind
    have h2 : shiftX t x = shiftX t y ↔ x = y := by
      simp only [shiftX,Prod.mk.injEq]
      constructor
      · intro h
        exact Prod.ext (by grind) h.2
      · intro h
        rw [h]
        grind
    simp only [pair,h1,h2]
  simp only [energy,sumMap,hp]

theorem shiftedNodup {Y : Config R} (hy : Y.Nodup) (t : R) :
    (Y.map (shiftX t)).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ hy
  intro x y h he
  simp only [shiftX,Prod.mk.injEq] at he
  exact h (Prod.ext (by grind) he.2)

def coupling (B : Bulk R) (X Y : Config R) : R :=
  vsum X fun x => vsum Y (pair B x)

theorem appendEnergy (B : Bulk R) (X Y : Config R) :
    energy B (X++Y) = energy B X + energy B Y + coupling B X Y := by
  have he : vsum Y (fun y => vsum X (pair B y)) = vsum X (fun x => vsum Y (pair B x)) := by
    rw [sum_switch]
    exact vsumCongr _ (fun _ _ => vsumCongr _ (fun _ _ => pairSymm _ _ _))
  have ht : 2*energy B (X ++ Y) = 2*energy B X + 2*energy B Y + 2*coupling B X Y := by
    unfold energy coupling
    simp only [twiceHalf,appendSum,sum_add]
    rw [he]
    grind
  grind

theorem translateAway {B : Bulk R} (hb : B.correct) (X Y : Config R) :
    ∃ t : R, ∀ x ∈ X, ∀ y ∈ Y.map (shiftX t), x ≠ y ∧ pair B x y < 0 := by
  obtain ⟨u,hu⟩ := boundedFirst X
  obtain ⟨v,hv⟩ := boundedFirst (Y.map (fun z => (-z.1,z.2)))
  let t := u+v+alpha B+1
  refine ⟨t,?_⟩
  intro x hx y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  have h1 := hu x hx
  have h2 : -z.1 ≤ v := hv _ (List.mem_map_of_mem hz)
  have ha := alphaPositive B hb
  have hg : alpha B+1 ≤ (shiftX t z).1 - x.1 := by
    change alpha B+1 ≤ z.1+t-x.1
    unfold t
    grind
  have hn : x ≠ shiftX t z := by intro hh; rw [hh] at hg; grind
  refine ⟨hn,?_⟩
  rw [pair,if_neg hn]
  apply distantPair ha
  have h3 := squareMono (by grind : (0:R) ≤ alpha B+1) hg
  have h4 := OrderedRing.sq_nonneg (a := x.2-(shiftX t z).2)
  have h5 := OrderedRing.sq_nonneg (a := alpha B)
  unfold d2 norm2 dot csub
  simp only
  grind

theorem negativeSum {I : Type} (X : List I) (f : I → R)
    (hn : 0 < X.length) (h : ∀ x ∈ X, f x < 0) : vsum X f < 0 := by
  cases X with
  | nil => simp at hn
  | cons x xs =>
    have h1 := h x List.mem_cons_self
    have h2 := sumCompare xs f (fun _ => 0)
      (fun y hy => Preorder.le_of_lt (h y (List.mem_cons_of_mem _ hy)))
    rw [sum_zero] at h2
    change f x + vsum xs f < 0
    grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem zeroEnergy {B : Bulk R} {v : R} (h : minimum B 0 v) : v = 0 := by
  obtain ⟨X,⟨_,hx⟩,he⟩ := h.1
  have hh : X = [] := List.eq_nil_of_length_eq_zero hx
  rw [hh] at he
  change (0:R)/2 = v at he
  rw [Field.div_eq_mul_inv] at he
  grind

theorem subaddStrict {B : Bulk R} (hb : B.correct) {F : Nat → R}
    (hm : ∀ n, minimum B n (F n)) (i j : Nat) (hi : 0 < i) (hj : 0 < j) :
    F (i+j) < F i + F j := by
  obtain ⟨X,⟨hx,lx⟩,he⟩ := (hm i).1
  obtain ⟨Y,⟨hy,ly⟩,he'⟩ := (hm j).1
  obtain ⟨t,h⟩ := translateAway hb X Y
  let Z := Y.map (shiftX t)
  have hz : Z.length = j := by simp only [Z,List.length_map,ly]
  have had : admissible (i+j) (X++Z) :=
    ⟨List.nodup_append.mpr ⟨hx,shiftedNodup hy t,fun x h1 z h2 => (h x h1 z h2).1⟩,
      by rw [List.length_append,lx,hz]⟩
  have hc : coupling B X Z < 0 := negativeSum X _ (by omega)
    (fun x h1 => negativeSum Z _ (by omega) (fun z h2 => (h x h1 z h2).2))
  have hl := (hm _).2 _ had
  have ht : energy B Z = F j := (shiftedEnergy B Y t).trans he'
  rw [appendEnergy,he,ht] at hl
  grind

theorem subadd {B : Bulk R} (hb : B.correct) {F : Nat → R}
    (hm : ∀ n, minimum B n (F n)) (i j : Nat) :
    F (i+j) ≤ F i + F j := by
  have hz := zeroEnergy (hm 0)
  by_cases hi : i = 0
  · rw [hi,Nat.zero_add,hz]; grind
  by_cases hj : j = 0
  · rw [hj,Nat.add_zero,hz]; grind
  exact Preorder.le_of_lt (subaddStrict hb hm i j (by omega) (by omega))

theorem repeated {B : Bulk R} (hb : B.correct) {F : Nat → R}
    (hm : ∀ n, minimum B n (F n)) (q m : Nat) : F (q*m) ≤ natR q * F m := by
  induction q with
  | zero =>
    rw [Nat.zero_mul,zeroEnergy (hm 0)]
    change (0:R) ≤ 0*F m
    grind
  | succ q ih =>
    rw [Nat.succ_mul,embedSucc]
    have hu := subadd hb hm (q*m) m
    grind

theorem additionExcess {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} (hm : ∀ n, minimum B n (F n))
    (n k : Nat) : F (n+k) - natR (n+k)*eStar B ≤
      F n - natR n * eStar B + upperC B * root (natR k) := by
  rw [natAdd]
  have h := subadd hb hm n k
  have h' := surfaceUpper hr hb hm k
  grind

end
end PlanarLJ.Analysis
