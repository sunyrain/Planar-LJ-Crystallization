import LJ.Model

/-!
An exact finite sum version of the polarization in §4.2. Coefficients
on the diagonal are allowed. All sums count ordered pairs; in the paper
the term with (f x - f y)² is a sum over unordered pairs.
-/
namespace PlanarLJ.Localization
open Std Lean.Grind PlanarLJ.Model PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {I J : Type}

theorem sum_add (X : List I) (a b : I → R) :
    vsum X (fun x => a x + b x) = vsum X a + vsum X b := by
  unfold vsum
  induction X with
  | nil => simp <;> grind
  | cons x xs ih => simp only [List.foldr_cons]; grind

theorem sum_mul (X : List I) (k : R) (a : I → R) :
    vsum X (fun x => k * a x) = k * vsum X a := by
  unfold vsum
  induction X with
  | nil => simp <;> grind
  | cons x xs ih => simp only [List.foldr_cons]; grind

theorem sum_zero (X : List I) : vsum X (fun _ => (0:R)) = 0 := by
  unfold vsum
  induction X with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons]; grind

theorem sum_switch (X : List I) (Y : List J) (f : I → J → R) :
    vsum X (fun x => vsum Y (f x)) = vsum Y (fun y => vsum X (fun x => f x y)) := by
  induction X with
  | nil =>
    change 0 = vsum Y (fun _ => (0:R))
    exact (sum_zero Y).symm
  | cons x xs ih =>
    change vsum Y (f x) + vsum xs (fun z => vsum Y (f z)) =
      vsum Y (fun y => f x y + vsum xs (fun z => f z y))
    rw [sum_add, ih]

def total (X : List I) (a : I → I → R) : R := vsum X (fun x => vsum X (a x))

theorem total_add (X : List I) (a b : I → I → R) :
    total X (fun x y => a x y + b x y) = total X a + total X b := by
  unfold total
  simp only [sum_add]

theorem total_mul (X : List I) (k : R) (a : I → I → R) :
    total X (fun x y => k * a x y) = k * total X a := by
  unfold total
  simp only [sum_mul]

def weightedRow (X : List I) (K : I → I → R) (f : I → R) : R :=
  total X (fun x y => K x y * (f x)^2)
def quadratic (X : List I) (K : I → I → R) (f : I → R) : R :=
  total X (fun x y => K x y * f x * f y)
def remainder (X : List I) (K : I → I → R) (f : I → R) : R :=
  total X (fun x y => K x y * (f x - f y)^2)

theorem polarization (X : List I) (K : I → I → R) (f : I → R)
    (hs : ∀ x y, K x y = K y x) :
    2 * weightedRow X K f = 2 * quadratic X K f + remainder X K f := by
  let a := fun x y => K x y * (f x)^2
  have hswap : total X (fun x y => a y x) = total X a := by
    exact sum_switch X X (fun x y => a y x)
  have hfun : (fun x y => a x y + a y x) =
      (fun x y => 2 * (K x y * f x * f y) + K x y * (f x - f y)^2) := by
    funext x y
    unfold a
    rw [hs y x]
    grind
  have he := congrArg (total X) hfun
  rw [total_add, hswap, total_add, total_mul] at he
  change 2 * total X a =
    2 * total X (fun x y => K x y * f x * f y) +
      total X (fun x y => K x y * (f x - f y)^2)
  exact Eq.trans (by grind : 2 * total X a = total X a + total X a) he

theorem squareTest (X : List I) (K : I → I → R) (f : I → R) (eps err : R)
    (he : 0 ≤ eps) (hs : ∀ x y, K x y = K y x)
    (hpsd : ∀ g, 0 ≤ quadratic X K g)
    (hr : -err ≤ eps * remainder X K f) :
    -err ≤ 2 * eps * weightedRow X K f := by
  have hp := OrderedRing.mul_nonneg he (hpsd f)
  have h := congrArg (fun t => eps * t) (polarization X K f hs)
  grind

theorem close_upper {a b d : R} (h : close a b d) : a-b < d := by
  unfold close modR at h
  split at h <;> grind

theorem close_lower {a b d : R} (h : close a b d) : -d < a-b := by
  unfold close modR at h
  split at h <;> grind

/-- A positive kernel test in the limit. No assumption of site positivity. -/
theorem limit_nonneg {a error : Nat → R} {l : R}
    (ha : limit a l) (he : limit error 0) (hb : ∀ n, -error n ≤ a n) : 0 ≤ l := by
  apply Classical.byContradiction
  intro hn
  have hl : l < 0 := by grind
  let d := -l / 3
  have h3 : (3:R) ≠ 0 := by grind
  have hscale : 3 * d = -l := by
    unfold d
    rw [Field.div_eq_mul_inv]
    have h := Field.mul_inv_cancel h3
    grind
  have hd : 0 < d := by grind
  obtain ⟨N,hN⟩ := ha d hd
  obtain ⟨M,hM⟩ := he d hd
  have h1 := close_upper (hN (max N M) (Nat.le_max_left _ _))
  have h2 := close_upper (hM (max N M) (Nat.le_max_right _ _))
  have h3' := hb (max N M)
  grind

end
end PlanarLJ.Localization
