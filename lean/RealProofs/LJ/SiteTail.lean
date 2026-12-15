import LJ.Packing

/-!
Uniform estimates on interactions with arbitrarily many sites.  The
geometric iteration terminates by a cardinality bound, so no infinite
sum, integral or externally evaluated constant is needed.
-/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem annulusPoint (B : Bulk R) (hb : B.correct) (x y : P R)
    (r : R) (hr : 0 < r) (hy : r^2 ≤ d2 x y) :
    r^6 * coeff B x y ≤ alpha B := by
  have hn : x ≠ y := by
    intro h
    rw [h] at hy
    unfold d2 norm2 dot csub at hy
    simp only at hy
    have h1 := OrderedRing.mul_pos hr hr
    grind
  have h := cubeMono (OrderedRing.sq_nonneg (a := r)) hy
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right h (coeffPos hb x y)
  have h2 := coeffPoly B x y hn
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem nr2 : (natR 2:R) = 2 := by change (0:R)+1+1 = 2; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem nr3 : (natR 3:R) = 3 := by change (0:R)+1+1+1 = 3; grind

theorem annulus (B : Bulk R) (hb : B.correct) (x : P R)
    {s : R} (hs : 0 < s) (m : Nat) (hm : 0 < m)
    {X : Config R} (hc : X.length ≤ (3*(2*m))*(3*(2*m)))
    (h : ∀ y ∈ X, (natR m * s)^2 ≤ d2 x y) :
    (natR m)^4 * s^6 * vsum X (coeff B x) ≤ 36 * alpha B := by
  have h1 := natGe (R := R) hm
  have h2 : 0 < (natR m:R) := by grind
  have h3 := OrderedRing.mul_pos h2 hs
  have hu := sumUpperScaled X _ _ _
    (fun y hy => annulusPoint B hb x y _ h3 (h y hy))
  have hm' := natOrder (R := R) hc
  simp only [natMul,nr3,nr2] at hm'
  have hv := OrderedRing.mul_le_mul_of_nonneg_left hm'
    (Preorder.le_of_lt (alphaPositive B hb))
  apply posCancel (OrderedRing.mul_pos h2 h2)
  grind

theorem tailAux (B : Bulk R) (hb : B.correct) (x : P R)
    {s : R} (hs : 0 < s) (fuel m : Nat) (hm : 0 < m)
    (X : Config R) (hx : Sep s X) (hc : X.length ≤ 2^fuel*m)
    (h : ∀ y ∈ X, (natR m * s)^2 ≤ d2 x y) :
    5 * (natR m)^4 * s^6 * vsum X (coeff B x) ≤ 192 * alpha B := by
  induction fuel generalizing X m with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at hc
    have h1 : m ≤ m*m := by
      have he := Nat.mul_le_mul_left m hm
      omega
    have h2 : (3*(2*m))*(3*(2*m)) = 36*(m*m) := by grind
    have h3 := annulus B hb x hs m hm (X := X) (by omega) h
    have ha := alphaPositive B hb
    grind
  | succ fuel ih =>
    obtain ⟨Y,Z,hp,hy,hz⟩ := partition X
      (fun y => d2 x y ≤ ((natR (2*m):R)*s)^2)
    obtain ⟨sy,sz,ys,zs⟩ := sepPart hx hp
    have cy := countDisk hs sy x (2*m) (by omega) hy
    have hy' := annulus B hb x hs m hm cy (fun y h' => h y (ys y h'))
    have cz : Z.length ≤ 2^fuel * (2*m) := by
      have hlen := lengthPart hp
      rw [Nat.pow_succ,Nat.mul_assoc] at hc
      omega
    have hz' := ih (2*m) (by omega) Z sz cz (fun z h' => by have := hz z h'; grind)
    rw [natMul,nr2] at hz'
    rw [vsumPerm hp,appendSum]
    grind

/-- Discrete counterpart of a tail bound, uniform in cardinality. -/
theorem tailEstimate (B : Bulk R) (hb : B.correct) (x : P R)
    {s : R} (hs : 0 < s) (m : Nat) (hm : 0 < m)
    (X : Config R) (hx : Sep s X)
    (h : ∀ y ∈ X, (natR m * s)^2 ≤ d2 x y) :
    5 * (natR m)^4 * s^6 * vsum X (coeff B x) ≤ 192 * alpha B := by
  have h1 := Nat.lt_two_pow_self (n := X.length)
  have h2 := Nat.mul_le_mul_left (2^X.length) hm
  apply tailAux B hb x hs X.length m hm X hx _ h
  omega

theorem rowTail (B : Bulk R) (hb : B.correct) (x : P R)
    {s A : R} (hs : 0 < s) (ha : s^6*A = alpha B)
    (X : Config R) (hx : Sep s X)
    (h : ∀ y ∈ X, (natR 2 * s)^2 ≤ d2 x y) :
    -(24*A) ≤ 5 * vsum X (pair B x) := by
  have h1 := tailEstimate B hb x hs 2 (by decide) X hx h
  rw [nr2,← ha] at h1
  have hs3 := cubePos hs
  have hs6 : 0 < s^6 := by have hh := OrderedRing.mul_pos hs3 hs3; grind
  have h2 : 5 * vsum X (coeff B x) ≤ 12*A := by
    apply posCancel hs6
    grind
  have h3 : vsum X (fun y => (-2) * coeff B x y) ≤ vsum X (pair B x) := by
    apply sumCompare
    intro y _
    rw [pairCoeff]
    have hh := OrderedRing.sq_nonneg (a := coeff B x y)
    grind
  rw [sum_mul] at h3
  grind

theorem rowBound (B : Bulk R) (hb : B.correct) (x : P R)
    {s A : R} (hs : 0 < s) (ha : s^6*A = alpha B)
    (X : Config R) (hx : Sep s X) :
    -180-24*A ≤ 5 * vsum X (pair B x) := by
  obtain ⟨Y,Z,hp,hy,hz⟩ := partition X
    (fun y => d2 x y ≤ ((natR 2:R)*s)^2)
  obtain ⟨sy,sz,_,_⟩ := sepPart hx hp
  have cy := countDisk hs sy x 2 (by decide) hy
  have hc := natOrder (R := R) cy
  simp only [natMul,nr2,nr3] at hc
  have hl := energyRowRaw B x Y
  have ht := rowTail B hb x hs ha Z sz (fun y h => by have := hz y h; grind)
  rw [vsumPerm hp,appendSum]
  grind

omit [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem permSite {x : P R} {X : Config R} (hx : x ∈ X) : ∃ Y, X.Perm (x :: Y) := by
  obtain ⟨Y,Z,h⟩ := List.mem_iff_append.mp hx
  rw [h]
  exact ⟨Z ++ Y, List.perm_append_comm⟩

/-- For a ground state, removing any site cannot lower the energy
    because a site can instead be placed very far away. -/
theorem siteNonpos (B : Bulk R) (hb : B.correct) {n : Nat} {v : R}
    (hm : minimum B n v) {X : Config R} (hx : admissible n X) (he : energy B X = v)
    (x : P R) (hp : x ∈ X) : vsum X (pair B x) ≤ 0 := by
  obtain ⟨Y,hY⟩ := permSite hp
  obtain ⟨p,hn,h⟩ := distant B hb Y
  have h1 := (List.nodup_cons.mp (hY.nodup hx.1)).2
  have h2 : admissible n (p::Y) := ⟨List.nodup_cons.mpr ⟨hn,h1⟩,hY.length_eq.symm.trans hx.2⟩
  have hv := hm.2 _ h2
  have hu := sumCompare Y (pair B p) (fun _ => 0) (fun y hy => Preorder.le_of_lt (h y hy))
  rw [sum_zero] at hu
  rw [energyPerm B hY,addOne] at he
  rw [addOne] at hv
  rw [vsumPerm hY]
  change pair B x x + vsum Y (pair B x) ≤ 0
  have hz : pair B x x = 0 := by simp [pair]
  grind

end
end PlanarLJ.Analysis
