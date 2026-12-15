import LJ.Quotient

/-! Directional first variation with no smoothness assumption on a minimizer.
We take difference quotients in the positive direction and its opposite. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

open PlanarLJ.Compact

def rightSide (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] : Approach R where
  ev := fun p => ∃ d : R, 0 < d ∧ ∀ t, 0 < t → t < d → p t
  top := ⟨1,by grind,fun _ _ _ => trivial⟩
  inhabit := by
    rintro p ⟨d,hd,h⟩
    have hh := twiceHalf d
    exact ⟨d/2,h _ (halfPos hd) (by grind)⟩
  mono := by
    rintro p q ⟨d,hd,h⟩ h'
    exact ⟨d,hd,fun t ht ht' => h' t (h t ht ht')⟩
  joint := by
    rintro p q ⟨d,hd,h⟩ ⟨e,he,h'⟩
    by_cases h1 : d ≤ e
    · exact ⟨d,hd,fun t ht ht' => ⟨h t ht ht',h' t ht (by grind)⟩⟩
    exact ⟨e,he,fun t ht ht' => ⟨h t ht (by grind),h' t ht ht'⟩⟩

theorem rightId : Near (rightSide R) (fun t => t) 0 := by
  intro d hd
  exact ⟨d,hd,fun t ht ht' => by grind⟩

theorem rightPos : (rightSide R).ev (fun t => 0 < t) :=
  ⟨1,by grind,fun _ ht _ => ht⟩

theorem nearPositive {I : Type} {G : Approach I} {u : I → R} {a : R}
    (h : Near G u a) (ha : 0 < a) : G.ev (fun t => 0 < u t) := by
  exact G.mono (h a ha) (fun _ _ => by grind)

theorem nearRecip {I : Type} {G : Approach I} {u : I → R} {a : R}
    (h : Near G u a) (ha : 0 < a) : Near G (fun t => 1/u t) (1/a) := by
  intro d hd
  have hp := halfPos ha
  have hx := OrderedRing.mul_pos ha hd
  apply G.mono (G.joint (h (a/2) hp) (h _ (OrderedRing.mul_pos hp hx)))
  intro i hi
  have hh := twiceHalf a
  have ht : 0 < u i := by grind
  have he := OrderedRing.mul_lt_mul_of_pos_right (by grind : a/2 < u i) hx
  have h1 := congrArg (fun z => z*u i) (divCancel 1 a ha)
  have h2 := congrArg (fun z => z*a) (divCancel 1 _ ht)
  have k := OrderedRing.mul_pos ha ht
  constructor
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : 1/u i ≤ 1/a-d)
      (Preorder.le_of_lt k)
    grind
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : 1/a+d ≤ 1/u i)
      (Preorder.le_of_lt k)
    grind

theorem evList {I J : Type} {G : Approach I} (Y : List J) (p : I → J → Prop)
    (h : ∀ y ∈ Y, G.ev (fun t => p t y)) : G.ev (fun t => ∀ y ∈ Y, p t y) := by
  induction Y with
  | nil => exact G.mono G.top (by simp)
  | cons y ys ih =>
    apply G.mono (G.joint (h y List.mem_cons_self)
      (ih (fun z hz => h z (List.mem_cons_of_mem _ hz))))
    intro t hh z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hh.1
    · exact hh.2 _ hz

theorem cancelEq {a b c : R} (hc : 0 < c) (he : c*a = c*b) : a = b := by
  have := posCancel (a := a) (c := b) hc (by grind)
  have := posCancel (a := b) (c := a) hc (by grind)
  grind

def moved (x v : P R) (t : R) := csub x (scale t v)
def incD (x v z : P R) (t : R) := 2*dot (csub z x) v + t*norm2 v

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem distMove (x v z : P R) (t : R) :
    d2 (moved x v t) z = d2 x z + t * incD x v z t := by
  unfold moved d2 incD norm2 dot csub scale
  simp only
  grind

theorem movingDist (x v z : P R) :
    Near (rightSide R) (fun t => d2 (moved x v t) z) (d2 x z) := by
  have h0 := rightId (R := R)
  have hi : Near (rightSide R) (incD x v z) (2*dot (csub z x) v) := by
    have hh := Compact.add (fixed (a := 2*dot (csub z x) v))
      (Compact.mul h0 (fixed (a := norm2 v)))
    rw [show 2*dot (csub z x) v + 0*norm2 v = 2*dot (csub z x) v by grind] at hh
    exact hh
  have h := Compact.add (fixed (a := d2 x z)) (Compact.mul h0 hi)
  rw [show d2 x z + 0*(2*dot (csub z x) v) = d2 x z by grind] at h
  simp only [distMove]
  exact h

def diffFactor (a d u w : R) : R :=
  (0-w) * (a/d^3) * (u*u+u*d+d*d) * (1/u^3) * (a*(1/u^3)+a/d^3-2)

def slope (B : Bulk R) (x v : P R) (t : R) (z : P R) :=
  diffFactor (alpha B) (d2 x z) (d2 (moved x v t) z) (incD x v z t)

def forceTerm (B : Bulk R) (x v z : P R) :=
  12*coeff B x z*(1-coeff B x z)*(dot (csub z x) v / d2 x z)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem divProd (a b : R) : a*(1/b) = a/b := by
  simp only [Field.div_eq_mul_inv]
  grind

theorem ljSlope {d u : R} (hd : 0 < d) (hu : 0 < u) (a w t : R)
    (h : u = d+t*w) : lj a u - lj a d = t * diffFactor a d u w := by
  have h1 := divCancel a _ (cubePos hd)
  have h2 := divCancel a _ (cubePos hu)
  have h3 := divCancel 1 _ (cubePos hu)
  have h4 : u^3 - d^3 = t*w*(u*u+u*d+d*d) := by rw [h]; grind
  have hh : a/u^3 - a/d^3 = t*((0-w)*(a/d^3)*(u*u+u*d+d*d)*(1/u^3)) := by
    apply cancelEq (cubePos hu)
    have := congrArg (fun z => z*(a/d^3)) h4
    have := congrArg (fun z => t*w*(a/d^3)*(u*u+u*d+d*d)*z) h3
    grind
  unfold lj diffFactor
  rw [divProd]
  have := congrArg (fun z => z*(a/u^3+a/d^3-2)) hh
  grind

theorem diffAtZero {d : R} (hd : 0 < d) (a q : R) :
    diffFactor a d d (2*q) = 12*(a/d^3)*(1-a/d^3)*(q/d) := by
  have h : d*d*(1/d^3) = 1/d := by
    apply cancelEq hd
    have := divCancel 1 _ (cubePos hd)
    have := divCancel 1 _ hd
    grind
  unfold diffFactor
  rw [divProd,← divProd q d,← h]
  grind

theorem slopeNear (B : Bulk R) (x v z : P R) (h : x ≠ z) :
    Near (rightSide R) (fun t => slope B x v t z) (forceTerm B x v z) := by
  have h0 := rightId (R := R)
  let d := d2 x z
  let a := alpha B
  have hd := squarePos x z h
  have hu := movingDist x v z
  have hi : Near (rightSide R) (incD x v z) (2*dot (csub z x) v) := by
    have hh := Compact.add (fixed (a := 2*dot (csub z x) v))
      (Compact.mul h0 (fixed (a := norm2 v)))
    rw [show 2*dot (csub z x) v + 0*norm2 v = 2*dot (csub z x) v by grind] at hh
    exact hh
  have hcube : Near (rightSide R) (fun t => (d2 (moved x v t) z)^3) (d^3) := by
    have he : ∀ w : R, w^3 = w*w*w := by intro w; grind
    simp only [he]
    exact Compact.mul (Compact.mul hu hu) hu
  have hr := nearRecip hcube (cubePos hd)
  have hs := Compact.add (Compact.add (Compact.mul hu hu) (Compact.mul hu (fixed (a := d))))
    (fixed (a := d*d))
  have h1 := Compact.mul (Compact.sub (fixed (a := 0)) hi) (fixed (a := a/d^3))
  have h2 := Compact.mul (Compact.mul h1 hs) hr
  have h3 := Compact.sub (Compact.add (Compact.mul (fixed (a := a)) hr)
    (fixed (a := a/d^3))) (fixed (a := 2))
  unfold forceTerm
  rw [coeff,if_neg h,← diffAtZero hd]
  exact Compact.mul h2 h3

theorem eventuallySeparate {X : Config R} {x : P R} (hn : x ∉ X) (v : P R) :
    (rightSide R).ev (fun t => ∀ z ∈ X, moved x v t ≠ z) := by
  apply evList
  intro z hz
  have h : x ≠ z := by intro he; exact hn (he ▸ hz)
  apply (rightSide R).mono (nearPositive (movingDist x v z) (squarePos x z h))
  intro t ht he
  rw [he] at ht
  unfold d2 norm2 dot csub at ht
  simp only at ht
  grind

theorem rowSlope (B : Bulk R) (x v : P R) (X : Config R) (hn : x ∉ X)
    (t : R) (ht : ∀ z ∈ X, moved x v t ≠ z) :
    energy B (moved x v t::X) - energy B (x::X) = t*vsum X (slope B x v t) := by
  have hh : vsum X (fun z => pair B (moved x v t) z - pair B x z) =
      vsum X (fun z => t*slope B x v t z) := by
    apply vsumCongr
    intro z hz
    have h : x ≠ z := by intro he; exact hn (he ▸ hz)
    rw [pair,if_neg (ht z hz),pair,if_neg h]
    exact ljSlope (squarePos x z h) (squarePos _ _ (ht z hz)) _ _ _ (distMove x v z t)
  rw [sumSub,sum_mul] at hh
  rw [addOne,addOne]
  grind

theorem directionalMin {B : Bulk R} {n : Nat} {m : R} (hm : minimum B n m)
    {x : P R} {Y : Config R} (hy : admissible n (x::Y)) (he : energy B (x::Y) = m) (v : P R) :
    0 ≤ vsum Y (forceTerm B x v) := by
  obtain ⟨hn,hd⟩ := List.nodup_cons.mp hy.1
  have hl : Near (rightSide R) (fun t => vsum Y (slope B x v t)) (vsum Y (forceTerm B x v)) := by
    apply Compact.sum
    intro z hz
    exact slopeNear B x v z (fun h => hn (h ▸ hz))
  apply Compact.lower hl
  apply (rightSide R).mono ((rightSide R).joint rightPos (eventuallySeparate hn v))
  intro t ht
  have hd' : moved x v t ∉ Y := fun hh => ht.2 _ hh rfl
  have ha : admissible n (moved x v t::Y) := ⟨List.nodup_cons.mpr ⟨hd',hd⟩,hy.2⟩
  have h1 := hm.2 _ ha
  have h2 := rowSlope B x v Y hn t ht.2
  apply posCancel ht.1
  grind

theorem forceBalance {B : Bulk R} {n : Nat} {m : R} (hm : minimum B n m)
    {X : Config R} (hx : admissible n X) (he : energy B X = m)
    {x : P R} (hp : x ∈ X) (v : P R) : vsum X (forceTerm B x v) = 0 := by
  obtain ⟨Y,hY⟩ := permSite hp
  have ha : admissible n (x::Y) := ⟨hY.nodup hx.1,hY.length_eq.symm.trans hx.2⟩
  rw [energyPerm B hY] at he
  have h1 := directionalMin hm ha he v
  have h2 := directionalMin hm ha he (scale (-1) v)
  have hh : vsum Y (forceTerm B x (scale (-1) v)) =
      vsum Y (fun y => -1*forceTerm B x v y) := by
    apply vsumCongr
    intro y _
    unfold forceTerm dot scale
    simp only [Field.div_eq_mul_inv]
    grind
  rw [sum_mul] at hh
  rw [vsumPerm hY]
  change forceTerm B x v x + vsum Y (forceTerm B x v) = 0
  have hz : forceTerm B x v x = 0 := by
    simp only [forceTerm,coeff]
    grind
  grind

end
end PlanarLJ.Analysis
